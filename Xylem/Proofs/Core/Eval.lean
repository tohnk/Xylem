import Xylem.Core.Eval

namespace Xylem.Core

/-!
Extrinsic Lean 4 operational semantics & safety proofs for the Core IR reference interpreter
(`Xylem/Core/Eval.lean`):
- `evalExpr_budget_monotone`: fundamental CompCert fueled-semantics monotonicity (results other than
  `.outOfSteps` are preserved under any larger evaluation budget).
- `evalExpr_env_congr`: environment agreement on a predicate `P` covering all variable atoms in `e`
  yields identical evaluation results.
- `decodeUtf8Strict_*`: strict RFC 3629 UTF-8 validation proofs (rejects lone continuations,
  `0xF5..0xFF`, and UTF-16 surrogates `0xED 0xA0..0xBF` — zero silent `U+FFFD` replacement).
- `evalUnary_int_no_internalError` & `evalBinary_int_no_internalError`: well-typed primitive
  operations never return `.internalError` (only `.ok` or a clean `.trap`).
-/

/-- Predicate asserting that every variable reference in an `Atom` satisfies `P`. -/
def AtomVars (P : String -> Prop) : Atom -> Prop
  | .var name _ => P name
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _ | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => True

def AtomsVars (P : String -> Prop) (atoms : List Atom) : Prop :=
  ∀ a ∈ atoms, AtomVars P a

/-! Predicate asserting that every variable atom (free or bound reference) in a `CoreExpr` satisfies `P`. -/
mutual
  def ExprBranchesVars (P : String -> Prop) : List (Int × CoreExpr) -> Prop
    | [] => True
    | (_, e) :: rest => ExprVars P e ∧ ExprBranchesVars P rest

  def ExprVars (P : String -> Prop) : CoreExpr -> Prop
    | .atom a => AtomVars P a
    | .stringLit _ => True
    | .unary _ a _ => AtomVars P a
    | .binary _ l r _ => AtomVars P l ∧ AtomVars P r
    | .callDirect _ args _ => AtomsVars P args
    | .callForeign _ args _ => AtomsVars P args
    | .primCall _ args _ => AtomsVars P args
    | .makeClosure _ caps _ => AtomsVars P caps
    | .callClosure cal args _ => AtomVars P cal ∧ AtomsVars P args
    | .makeTuple es _ => AtomsVars P es
    | .tupleProj t _ _ => AtomVars P t
    | .makeRecord _ fs _ => AtomsVars P fs
    | .recordProj t _ _ _ => AtomVars P t
    | .recordSetInPlace t _ _ v _ => AtomVars P t ∧ AtomVars P v
    | .makeCtor _ _ fs _ => AtomsVars P fs
    | .ctorTag t _ => AtomVars P t
    | .ctorProj t _ _ _ _ => AtomVars P t
    | .makeArray es _ => AtomsVars P es
    | .arraySet a i v _ => AtomVars P a ∧ AtomVars P i ∧ AtomVars P v
    | .arraySwap a i j _ => AtomVars P a ∧ AtomVars P i ∧ AtomVars P j
    | .borrowVal t _ => AtomVars P t
    | .takeOwned t _ => AtomVars P t
    | .cloneVal t _ => AtomVars P t
    | .dropVal t _ => AtomVars P t
    | .freeShallow t => AtomVars P t
    | .letVal _ _ rhs body => ExprVars P rhs ∧ ExprVars P body
    | .caseBool s t f _ => AtomVars P s ∧ ExprVars P t ∧ ExprVars P f
    | .caseInt s brs defBr _ => AtomVars P s ∧ ExprBranchesVars P brs ∧ ExprVars P defBr
    | .trap _ _ => True
end

theorem findIntBranch_vars {P : String -> Prop} {n : Int} {brs : List (Int × CoreExpr)} {e : CoreExpr}
    (hBrs : ExprBranchesVars P brs) (hFind : findIntBranch n brs = some e) :
    ExprVars P e := by
  induction brs with
  | nil => simp [findIntBranch] at hFind
  | cons kv rest ih =>
    rcases kv with ⟨k, br⟩
    unfold findIntBranch at hFind
    split at hFind
    · simp only [Option.some.injEq] at hFind
      subst hFind
      exact hBrs.1
    · exact ih hBrs.2 hFind

/-- Two value environments agree on every variable name satisfying `P`. -/
def EnvEquiv (P : String -> Prop) (env1 env2 : ValEnv) : Prop :=
  ∀ name, P name → lookupVal name env1 = lookupVal name env2

theorem EnvEquiv.refl (P : String -> Prop) (env : ValEnv) : EnvEquiv P env env :=
  fun _ _ => rfl

theorem EnvEquiv.cons {P : String -> Prop} {env1 env2 : ValEnv} (h : EnvEquiv P env1 env2)
    (name : String) (v : Val) :
    EnvEquiv P ((name, v) :: env1) ((name, v) :: env2) := by
  intro n hn
  unfold lookupVal
  split
  · rfl
  · exact h n hn

theorem EnvEquiv.cons_ignored_right {P : String -> Prop} {env1 env2 : ValEnv}
    (h : EnvEquiv P env1 env2) {name : String} (hNotP : ¬P name) (v : Val) :
    EnvEquiv P env1 ((name, v) :: env2) := by
  intro n hn
  have hne : (name == n) = false := beq_false_of_ne (fun heq => hNotP (heq ▸ hn))
  rw [h n hn]
  simp [lookupVal, hne]

theorem evalAtom_envEquiv {P : String -> Prop} {env1 env2 : ValEnv} {a : Atom}
    (hEnv : EnvEquiv P env1 env2) (hA : AtomVars P a) :
    evalAtom env1 a = evalAtom env2 a := by
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => rfl
  | var name _ =>
    simp only [evalAtom, hEnv name hA]

theorem evalAtoms_envEquiv {P : String -> Prop} {env1 env2 : ValEnv} {atoms : List Atom}
    {acc : List Val} (hEnv : EnvEquiv P env1 env2) (hAs : AtomsVars P atoms) :
    evalAtoms env1 atoms acc = evalAtoms env2 atoms acc := by
  induction atoms generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    unfold evalAtoms
    have hA : AtomVars P a := hAs a (List.Mem.head _)
    have hRest : AtomsVars P rest := fun x hx => hAs x (List.Mem.tail _ hx)
    rw [evalAtom_envEquiv hEnv hA]
    cases evalAtom env2 a with
    | ok v => exact ih hRest
    | trap _ | outOfSteps | internalError _ => rfl

/-- **Environment Congruence:** Evaluating `e` under two environments agreeing on `P`
    (with `ExprVars P e`) produces the exact same `StepResult`. -/
theorem evalExpr_env_congr {P : String -> Prop} (budget : Nat) (prog : CoreProgram) {ids : ContainerIds}
    {env1 env2 : ValEnv} {e : CoreExpr}
    (hEnv : EnvEquiv P env1 env2) (hVars : ExprVars P e) :
    evalExpr budget prog ids env1 e = evalExpr budget prog ids env2 e := by
  induction budget generalizing ids env1 env2 e with
  | zero => rfl
  | succ b' ih =>
    cases e with
    | atom a => simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | stringLit _ => rfl
    | unary op a ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | binary op l r ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1, evalAtom_envEquiv hEnv hVars.2]
    | callDirect fn args ty =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | callForeign cSym args ty => rfl
    | primCall op args ty =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | makeClosure clo caps ty =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | callClosure cal args ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1, evalAtoms_envEquiv hEnv hVars.2]
    | makeTuple es ty =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | tupleProj t idx ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | makeRecord mn fs ty =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | recordProj t mn idx ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | recordSetInPlace t mn idx v ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1, evalAtom_envEquiv hEnv hVars.2]
    | makeCtor mn tag fs ty =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | ctorTag t mn =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | ctorProj t mn tag idx ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | makeArray es et =>
      simp only [evalExpr, evalAtoms_envEquiv hEnv hVars]
    | arraySet a i v et =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1, evalAtom_envEquiv hEnv hVars.2.1,
                 evalAtom_envEquiv hEnv hVars.2.2]
    | arraySwap a i j et =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1, evalAtom_envEquiv hEnv hVars.2.1,
                 evalAtom_envEquiv hEnv hVars.2.2]
    | borrowVal t ty => simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | takeOwned t ty => simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | cloneVal t ty => simp only [evalExpr, evalAtom_envEquiv hEnv hVars]
    | dropVal _ _ => rfl
    | freeShallow _ => rfl
    | trap _ _ => rfl
    | letVal name ty rhs body =>
      simp only [evalExpr]
      rw [ih hEnv hVars.1]
      cases evalExpr b' prog ids env2 rhs with
      | ok next v => exact ih (hEnv.cons name v) hVars.2
      | trap _ | outOfSteps | internalError _ => rfl
    | caseBool s onT onF ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1]
      cases evalAtom env2 s with
      | ok val =>
        cases val with
        | bool b =>
          cases b
          · exact ih hEnv hVars.2.2
          · exact ih hEnv hVars.2.1
        | _ => rfl
      | trap _ | outOfSteps | internalError _ => rfl
    | caseInt s brs defBr ty =>
      simp only [evalExpr, evalAtom_envEquiv hEnv hVars.1]
      cases evalAtom env2 s with
      | ok val =>
        cases val with
        | int n =>
          dsimp only
          cases hfind : findIntBranch n brs with
          | none => exact ih hEnv hVars.2.2
          | some br => exact ih hEnv (findIntBranch_vars hVars.2.1 hfind)
        | _ => rfl
      | trap _ | outOfSteps | internalError _ => rfl

theorem evalCloStep_mono {prog : CoreProgram}
    {step1 step2 : EvalStep} {ids : ContainerIds}
    (hStep : ∀ s env e res, res ≠ .outOfSteps -> step1 s env e = res -> step2 s env e = res)
    {cloVal : Val} {cArgs : List Val} {res : StepResult}
    (hNe : res ≠ .outOfSteps) (h : evalCloStep prog step1 ids cloVal cArgs = res) :
    evalCloStep prog step2 ids cloVal cArgs = res := by
  unfold evalCloStep at h ⊢
  cases cloVal with
  | closure cloFnName capVals =>
    simp only at h ⊢
    cases hclo : lookupClo cloFnName prog.closures with
    | none => simp [hclo] at h ⊢; exact h
    | some clo =>
      simp only [hclo] at h ⊢
      by_cases hAr : (capVals.length != clo.captures.length || cArgs.length != clo.params.length) = true
      · simp only [hAr, ↓reduceIte] at h ⊢; exact h
      · simp only [hAr, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact hStep _ _ _ res hNe h
  | gcRemapFn _ _ _ => exact h
  | _ => exact h

theorem evalGcBfs_mono {prog : CoreProgram}
    {step1 step2 : EvalStep} {ids : ContainerIds}
    (hStep : ∀ s env e res, res ≠ .outOfSteps -> step1 s env e = res -> step2 s env e = res)
    (oldUid : Int) (elems : List Val) (chFn : Val)
    (fuel : Nat) (fwd : List (Nat × Nat)) (ord q : List Nat)
    {res : Except StepResult (ContainerIds × List (Nat × Nat) × List Nat)}
    (hNe : res ≠ .error .outOfSteps)
    (h : evalGcBfs prog step1 ids oldUid elems chFn fuel fwd ord q = res) :
    evalGcBfs prog step2 ids oldUid elems chFn fuel fwd ord q = res := by
  induction fuel generalizing ids fwd ord q with
  | zero =>
    simp [evalGcBfs] at h
    exact absurd h.symm hNe
  | succ f' ih =>
    cases q with
    | nil => exact h
    | cons cur rest =>
      simp only [evalGcBfs] at h ⊢
      cases he : elems[cur]? with
      | none => simp [he] at h ⊢; exact h
      | some curVal =>
        simp only [he] at h ⊢
        cases hclo : evalCloStep prog step1 ids chFn [curVal] with
        | outOfSteps =>
          simp [hclo] at h
          exact absurd h.symm hNe
        | trap r =>
          have hclo2 := evalCloStep_mono hStep (by simp) hclo
          simp only [hclo] at h; rw [hclo2]; exact h
        | internalError m =>
          have hclo2 := evalCloStep_mono hStep (by simp) hclo
          simp only [hclo] at h; rw [hclo2]; exact h
        | ok next v =>
          have hclo2 := evalCloStep_mono hStep (by simp) hclo
          simp only [hclo] at h; rw [hclo2]
          cases v with
          | array childVals =>
            simp only at h ⊢
            cases hfold : childVals.foldlM (fun x c => evalGcAddNode oldUid elems.length x.1 x.2.1 x.2.2 c) (fwd, ord, rest) with
            | error er => simp [hfold] at h ⊢; exact h
            | ok st1 =>
              simp only [hfold] at h ⊢
              exact ih st1.1 st1.2.1 st1.2.2 h
          | _ => exact h

theorem evalGcBuildNew_mono {prog : CoreProgram}
    {step1 step2 : EvalStep} {ids : ContainerIds}
    (hStep : ∀ s env e res, res ≠ .outOfSteps -> step1 s env e = res -> step2 s env e = res)
    (elems : List Val) (rmFn remapIdClo : Val)
    (rem : List Nat) (acc : List Val)
    {res : Except StepResult (ContainerIds × List Val)}
    (hNe : res ≠ .error .outOfSteps)
    (h : evalGcBuildNew prog step1 ids elems rmFn remapIdClo rem acc = res) :
    evalGcBuildNew prog step2 ids elems rmFn remapIdClo rem acc = res := by
  induction rem generalizing ids acc with
  | nil => exact h
  | cons oldIdx rest ih =>
    simp only [evalGcBuildNew] at h ⊢
    cases he : elems[oldIdx]? with
    | none => simp [he] at h ⊢; exact h
    | some oldVal =>
      simp only [he] at h ⊢
      cases hclo : evalCloStep prog step1 ids rmFn [oldVal, remapIdClo] with
      | outOfSteps =>
        simp [hclo] at h
        exact absurd h.symm hNe
      | trap r =>
        have hclo2 := evalCloStep_mono hStep (by simp) hclo
        simp only [hclo] at h; rw [hclo2]; exact h
      | internalError m =>
        have hclo2 := evalCloStep_mono hStep (by simp) hclo
        simp only [hclo] at h; rw [hclo2]; exact h
      | ok next nv =>
        have hclo2 := evalCloStep_mono hStep (by simp) hclo
        simp only [hclo] at h; rw [hclo2]
        exact ih (nv :: acc) h

theorem evalParMapLoop_mono {prog : CoreProgram}
    {step1 step2 : EvalStep} {ids : ContainerIds}
    (hStep : ∀ s env e res, res ≠ .outOfSteps -> step1 s env e = res -> step2 s env e = res)
    (fVal : Val) (rem acc : List Val) {res : StepResult}
    (hNe : res ≠ .outOfSteps)
    (h : evalParMapLoop prog step1 ids fVal rem acc = res) :
    evalParMapLoop prog step2 ids fVal rem acc = res := by
  induction rem generalizing ids acc with
  | nil => exact h
  | cons x xs ih =>
    simp only [evalParMapLoop] at h ⊢
    cases hclo : evalCloStep prog step1 ids fVal [x] with
    | outOfSteps =>
      simp [hclo] at h
      exact absurd h.symm hNe
    | trap r =>
      have hclo2 := evalCloStep_mono hStep (by simp) hclo
      simp only [hclo] at h; rw [hclo2]; exact h
    | internalError m =>
      have hclo2 := evalCloStep_mono hStep (by simp) hclo
      simp only [hclo] at h; rw [hclo2]; exact h
    | ok next y =>
      have hclo2 := evalCloStep_mono hStep (by simp) hclo
      simp only [hclo] at h; rw [hclo2]
      exact ih (y :: acc) h

theorem evalSlotMapDrainLoop_mono {prog : CoreProgram}
    {step1 step2 : EvalStep} {ids : ContainerIds}
    (hStep : ∀ s env e res, res ≠ .outOfSteps -> step1 s env e = res -> step2 s env e = res)
    (fnVal : Val) (slots : List (Int × Option Val)) (acc : Val) {res : StepResult}
    (hNe : res ≠ .outOfSteps)
    (h : evalSlotMapDrainLoop prog step1 ids fnVal slots acc = res) :
    evalSlotMapDrainLoop prog step2 ids fnVal slots acc = res := by
  induction slots generalizing ids acc with
  | nil => exact h
  | cons entry rest ih =>
    rcases entry with ⟨gen, optV⟩
    cases optV with
    | none =>
      simp only [evalSlotMapDrainLoop] at h ⊢
      exact ih acc h
    | some v =>
      simp only [evalSlotMapDrainLoop] at h ⊢
      cases hclo : evalCloStep prog step1 ids fnVal [acc, v] with
      | outOfSteps =>
        simp [hclo] at h
        exact absurd h.symm hNe
      | trap r =>
        have hclo2 := evalCloStep_mono hStep (by simp) hclo
        simp only [hclo] at h; rw [hclo2]; exact h
      | internalError m =>
        have hclo2 := evalCloStep_mono hStep (by simp) hclo
        simp only [hclo] at h; rw [hclo2]; exact h
      | ok next acc' =>
        have hclo2 := evalCloStep_mono hStep (by simp) hclo
        simp only [hclo] at h; rw [hclo2]
        exact ih acc' h

theorem evalPrimCall_mono {prog : CoreProgram}
    {step1 step2 : EvalStep} {ids : ContainerIds}
    (hStep : ∀ s env e res, res ≠ .outOfSteps -> step1 s env e = res -> step2 s env e = res)
    (op : CorePrimOp) (argVals : List Val) (retTy : Ty) {res : StepResult}
    (hNe : res ≠ .outOfSteps)
    (h : evalPrimCall prog step1 ids op argVals retTy = res) :
    evalPrimCall prog step2 ids op argVals retTy = res := by
  cases op with
  | vecNew _ | arenaTryGet | arenaNext | slotMapGet | slotMapNext | slotMapSet | slotMapRemove | compactSlotMapGet | compactSlotMapNext | compactSlotMapSet | compactSlotMapRemove
  | secMapSet | secMapGet | secMapRemove | compactSecMapSet | compactSecMapGet | compactSecMapRemove | gcArenaTryGet | gcArenaSet | taskScope | taskScopeWith | taskSpawn | chanSelect2 | chanSelect2Timeout | consoleReadLineCancel | processRunCancel | processRunBytes | processSpawn | processWriteStdin | processCloseStdin | processReadStdout | processReadStderr | processKill | processWaitCancel | processClose | dirCwd | fileIsDir | fileStat | fileSeek | fileTryLock | envAll | trapCatchPure
  | arrayPop | arrayReplace | arraySlice | arrayTrySlice | sliceTryGet | sliceSub | sliceTrySub
  | stringSlice | stringTrySlice | strSliceSub | strSliceTrySub | strSliceCharAt =>
    unfold evalPrimCall at h ⊢
    exact h
  | slotMapUpdate =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons smVal rest =>
      cases smVal with
      | slotMap uid slots freeList liveLen =>
        cases rest with
        | cons idVal rest2 =>
          cases idVal with
          | slotId idUid idx gen =>
            cases rest2 with
            | cons fnVal rest3 =>
              cases rest3 with
              | nil =>
                simp only at h ⊢
                by_cases hOob : (idUid != uid || decide (idx < 0) || decide (idx ≥ Int.ofNat slots.length)) = true
                · simp only [hOob, ite_true] at h ⊢; exact h
                · simp only [hOob] at h ⊢
                  cases hSlot : slots[idx.toNat]? with
                  | none => simp only [hSlot] at h ⊢; exact h
                  | some entry =>
                    rcases entry with ⟨slotGen, mOld⟩
                    cases mOld with
                    | none => simp only [hSlot] at h ⊢; exact h
                    | some oldVal =>
                      simp only [hSlot] at h ⊢
                      by_cases hGen : (slotGen == gen) = true
                      · simp only [hGen, ite_true] at h ⊢
                        cases hc : evalCloStep prog step1 ids fnVal [oldVal] with
                        | outOfSteps => simp [hc] at h; exact absurd h.symm hNe
                        | trap r =>
                          have hc' := evalCloStep_mono hStep (by simp) hc
                          simp only [hc] at h; rw [hc']; exact h
                        | internalError m =>
                          have hc' := evalCloStep_mono hStep (by simp) hc
                          simp only [hc] at h; rw [hc']; exact h
                        | ok next nv =>
                          have hc' := evalCloStep_mono hStep (by simp) hc
                          simp only [hc] at h; rw [hc']; exact h
                      · simp only [hGen] at h ⊢; exact h
              | cons _ _ => exact h
            | nil => exact h
          | _ => exact h
        | nil => exact h
      | _ => exact h
    | nil => exact h
  | compactSlotMapUpdate =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons smVal rest =>
      cases smVal with
      | compactSlotMap uid slots freeList liveLen =>
        cases rest with
        | cons idVal rest2 =>
          cases idVal with
          | compactSlotId idUid idx gen =>
            cases rest2 with
            | cons fnVal rest3 =>
              cases rest3 with
              | nil =>
                simp only at h ⊢
                by_cases hOob : (idUid != uid || decide (idx < 0) || decide (idx ≥ Int.ofNat slots.length)) = true
                · simp only [hOob, ite_true] at h ⊢; exact h
                · simp only [hOob] at h ⊢
                  cases hSlot : slots[idx.toNat]? with
                  | none => simp only [hSlot] at h ⊢; exact h
                  | some entry =>
                    rcases entry with ⟨slotGen, mOld⟩
                    cases mOld with
                    | none => simp only [hSlot] at h ⊢; exact h
                    | some oldVal =>
                      simp only [hSlot] at h ⊢
                      by_cases hGen : (slotGen == gen) = true
                      · simp only [hGen, ite_true] at h ⊢
                        cases hc : evalCloStep prog step1 ids fnVal [oldVal] with
                        | outOfSteps => simp [hc] at h; exact absurd h.symm hNe
                        | trap r =>
                          have hc' := evalCloStep_mono hStep (by simp) hc
                          simp only [hc] at h; rw [hc']; exact h
                        | internalError m =>
                          have hc' := evalCloStep_mono hStep (by simp) hc
                          simp only [hc] at h; rw [hc']; exact h
                        | ok next nv =>
                          have hc' := evalCloStep_mono hStep (by simp) hc
                          simp only [hc] at h; rw [hc']; exact h
                      · simp only [hGen] at h ⊢; exact h
              | cons _ _ => exact h
            | nil => exact h
          | _ => exact h
        | nil => exact h
      | _ => exact h
    | nil => exact h
  | slotMapDrain =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons smVal rest =>
      cases smVal with
      | slotMap _ slots _ _ =>
        cases rest with
        | cons initVal rest2 =>
          cases rest2 with
          | cons fnVal rest3 =>
            cases rest3 with
            | nil => exact evalSlotMapDrainLoop_mono hStep fnVal slots initVal hNe h
            | cons _ _ => exact h
          | nil => exact h
        | nil => exact h
      | _ => exact h
    | nil => exact h
  | compactSlotMapDrain =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons smVal rest =>
      cases smVal with
      | compactSlotMap _ slots _ _ =>
        cases rest with
        | cons initVal rest2 =>
          cases rest2 with
          | cons fnVal rest3 =>
            cases rest3 with
            | nil => exact evalSlotMapDrainLoop_mono hStep fnVal slots initVal hNe h
            | cons _ _ => exact h
          | nil => exact h
        | nil => exact h
      | _ => exact h
    | nil => exact h
  | parJoin =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons fVal rest =>
      cases rest with
      | cons gVal rest2 =>
        cases rest2 with
        | nil =>
          simp only at h ⊢
          cases h1 : evalCloStep prog step1 ids fVal [.unit] with
          | outOfSteps => simp [h1] at h; exact absurd h.symm hNe
          | trap r =>
            have h1' := evalCloStep_mono hStep (by simp) h1
            simp only [h1] at h; rw [h1']; exact h
          | internalError m =>
            have h1' := evalCloStep_mono hStep (by simp) h1
            simp only [h1] at h; rw [h1']; exact h
          | ok next v1 =>
            have h1' := evalCloStep_mono hStep (by simp) h1
            simp only [h1] at h; rw [h1']; dsimp only
            cases h2 : evalCloStep prog step1 next gVal [.unit] with
            | outOfSteps => simp [h2] at h; exact absurd h.symm hNe
            | trap r =>
              have h2' := evalCloStep_mono hStep (by simp) h2
              simp only [h2] at h; rw [h2']; exact h
            | internalError m =>
              have h2' := evalCloStep_mono hStep (by simp) h2
              simp only [h2] at h; rw [h2']; exact h
            | ok next v2 =>
              have h2' := evalCloStep_mono hStep (by simp) h2
              simp only [h2] at h; rw [h2']; exact h
        | cons _ _ => exact h
      | nil => exact h
    | nil => exact h
  | parMap =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons aVal rest =>
      cases aVal with
      | array elems =>
        cases rest with
        | cons fVal rest2 =>
          cases rest2 with
          | nil => exact evalParMapLoop_mono hStep fVal elems [] hNe h
          | cons _ _ => exact h
        | nil => exact h
      | _ => exact h
    | nil => exact h
  | gcArenaCompact =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons gcVal rest =>
      cases gcVal with
      | gcArena oldUid elems =>
        cases rest with
        | cons rootsVal rest2 =>
          cases rootsVal with
          | array rootVals =>
            cases rest2 with
            | cons chFn rest3 =>
              cases rest3 with
              | cons rmFn rest4 =>
                cases rest4 with
                | nil =>
                  simp only at h ⊢
                  cases ha : ids.advance .gcArenaNew with
                  | none => simp [ha] at h ⊢; exact h
                  | some reserved =>
                    simp only [ha] at h ⊢
                    cases hinit : rootVals.foldlM (fun x r => evalGcAddNode oldUid elems.length x.1 x.2.1 x.2.2 r) ([], [], []) with
                    | error er => simp [hinit] at h ⊢; exact h
                    | ok st0 =>
                      simp only [hinit] at h ⊢
                      cases hbfs : evalGcBfs prog step1 reserved oldUid elems chFn (elems.length + rootVals.length + 16) st0.1 st0.2.1 st0.2.2 with
                      | error er =>
                        simp only [hbfs] at h
                        subst h
                        have hbfs2 := evalGcBfs_mono hStep oldUid elems chFn _ _ _ _ (by intro heq; injection heq with hOos; exact hNe hOos) hbfs
                        rw [hbfs2]
                      | ok bfsRes =>
                        rcases bfsRes with ⟨afterBfs, fwdFin, ordFin⟩
                        simp only [hbfs] at h
                        have hbfs2 := evalGcBfs_mono hStep oldUid elems chFn _ _ _ _ (by simp) hbfs
                        rw [hbfs2]
                        dsimp only
                        cases hbn : evalGcBuildNew prog step1 afterBfs elems rmFn (.gcRemapFn oldUid (Int.ofNat ids.arena) fwdFin) ordFin [] with
                        | error er =>
                          simp only [hbn] at h
                          subst h
                          have hbn2 := evalGcBuildNew_mono hStep elems rmFn _ _ _ (by intro heq; injection heq with hOos; exact hNe hOos) hbn
                          rw [hbn2]
                        | ok newElems =>
                          simp only [hbn] at h
                          have hbn2 := evalGcBuildNew_mono hStep elems rmFn _ _ _ (by simp) hbn
                          rw [hbn2]
                          exact h
                | cons _ _ => exact h
              | nil => exact h
            | nil => exact h
          | _ => exact h
        | nil => exact h
      | _ => exact h
    | nil => exact h

/-- **CompCert-Style Budget Monotonicity:**
    Any non-`.outOfSteps` evaluation result at budget `b1` is identical at every budget `b2 ≥ b1`. -/
theorem evalExpr_budget_monotone {b1 b2 : Nat} {prog : CoreProgram} {env : ValEnv} {ids : ContainerIds}
    {e : CoreExpr} {res : StepResult}
    (hle : b1 ≤ b2) (hNe : res ≠ .outOfSteps) (h : evalExpr b1 prog ids env e = res) :
    evalExpr b2 prog ids env e = res := by
  induction b1 generalizing ids b2 env e res with
  | zero =>
    simp [evalExpr] at h
    exact absurd h.symm hNe
  | succ b1' ih =>
    cases b2 with
    | zero => omega
    | succ b2' =>
      have hle' : b1' ≤ b2' := Nat.le_of_succ_le_succ hle
      cases e with
      | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _ | callForeign _ _ _
      | makeClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
      | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _ | ctorTag _ _
      | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
      | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
        exact h
      | callDirect fnName args retTy =>
        simp only [evalExpr] at h ⊢
        cases hfn : lookupFn fnName prog.functions with
        | none => simp [hfn] at h ⊢; exact h
        | some fn =>
          simp only [hfn] at h ⊢
          by_cases har : (args.length != fn.params.length) = true
          · simp only [har] at h ⊢; exact h
          · simp only [har] at h ⊢
            cases hat : evalAtoms env args [] with
            | error er => simp [hat] at h ⊢; exact h
            | ok argVals =>
              simp only [hat] at h ⊢
              exact ih hle' hNe h
      | primCall op args retTy =>
        simp only [evalExpr] at h ⊢
        cases hat : evalAtoms env args [] with
        | error er => simp [hat] at h ⊢; exact h
        | ok argVals =>
          simp only [hat] at h ⊢
          exact evalPrimCall_mono (fun _ env' e' r' hr' hev' => ih hle' hr' hev') op argVals retTy hNe h
      | callClosure callee args retTy =>
        simp only [evalExpr] at h ⊢
        cases hc : evalAtom env callee with
        | ok v =>
          simp only [hc] at h ⊢
          cases v with
          | closure cloName capVals =>
            simp only at h ⊢
            cases hclo : lookupClo cloName prog.closures with
            | none => simp [hclo] at h ⊢; exact h
            | some clo =>
              simp only [hclo] at h ⊢
              by_cases hcap : (capVals.length != clo.captures.length) = true
              · simp only [hcap] at h ⊢; exact h
              · simp only [hcap] at h ⊢
                by_cases har : (args.length != clo.params.length) = true
                · simp only [har] at h ⊢; exact h
                · simp only [har] at h ⊢
                  cases hat : evalAtoms env args [] with
                  | error er => simp [hat] at h ⊢; exact h
                  | ok argVals =>
                    simp only [hat] at h ⊢
                    exact ih hle' hNe h
          | _ => exact h
        | trap _ | outOfSteps | internalError _ => simp [hc] at h ⊢; exact h
      | letVal name ty rhs body =>
        simp only [evalExpr] at h ⊢
        cases hr : evalExpr b1' prog ids env rhs with
        | ok next v =>
          simp only [hr] at h
          have hr2 : evalExpr b2' prog ids env rhs = .ok next v := ih hle' (by simp) hr
          rw [hr2]
          exact ih hle' hNe h
        | trap r =>
          simp only [hr] at h
          subst h
          have hr2 : evalExpr b2' prog ids env rhs = .trap r := ih hle' (by simp) hr
          rw [hr2]
        | internalError m =>
          simp only [hr] at h
          subst h
          have hr2 : evalExpr b2' prog ids env rhs = .internalError m := ih hle' (by simp) hr
          rw [hr2]
        | outOfSteps =>
          simp only [hr] at h
          exact absurd h.symm hNe
      | caseBool scrut onT onF ty =>
        simp only [evalExpr] at h ⊢
        cases hs : evalAtom env scrut with
        | ok v =>
          simp only [hs] at h ⊢
          cases v with
          | bool b =>
            cases b
            · exact ih hle' hNe h
            · exact ih hle' hNe h
          | _ => exact h
        | trap _ | outOfSteps | internalError _ => simp [hs] at h ⊢; exact h
      | caseInt scrut brs defBr ty =>
        simp only [evalExpr] at h ⊢
        cases hs : evalAtom env scrut with
        | ok v =>
          simp only [hs] at h ⊢
          cases v with
          | int n =>
            simp only at h ⊢
            cases hf : findIntBranch n brs with
            | none => simp only [hf] at h ⊢; exact ih hle' hNe h
            | some br => simp only [hf] at h ⊢; exact ih hle' hNe h
          | _ => exact h
        | trap _ | outOfSteps | internalError _ => simp [hs] at h ⊢; exact h

/-! ### RFC 3629 Strict UTF-8 Validation Soundness (No Silent `U+FFFD` Replacement) -/

theorem decodeUtf8Strict_empty : decodeUtf8Strict [] = .ok "" := rfl

theorem decodeUtf8Strict_rejects_lone_continuation {b : Nat} {rest : List Nat}
    (hlo : 0x80 ≤ b) (hhi : b ≤ 0xBF) :
    decodeUtf8Strict (b :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  have h1 : ¬(b ≤ 0x7F) := by omega
  have h2 : ¬(0xC2 ≤ b ∧ b ≤ 0xDF) := by omega
  have h3 : ¬(0xE0 ≤ b ∧ b ≤ 0xEF) := by omega
  have h4 : ¬(0xF0 ≤ b ∧ b ≤ 0xF4) := by omega
  simp [h1, h2, h3, h4]

theorem decodeUtf8Strict_rejects_high_invalid {b : Nat} {rest : List Nat}
    (hhi : 0xF5 ≤ b) :
    decodeUtf8Strict (b :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  have h1 : ¬(b ≤ 0x7F) := by omega
  have h2 : ¬(0xC2 ≤ b ∧ b ≤ 0xDF) := by omega
  have h3 : ¬(0xE0 ≤ b ∧ b ≤ 0xEF) := by omega
  have h4 : ¬(0xF0 ≤ b ∧ b ≤ 0xF4) := by omega
  simp [h1, h2, h3, h4]

theorem decodeUtf8Strict_rejects_utf16_surrogate {b1 b2 : Nat} {rest : List Nat}
    (hSurr : 0xA0 ≤ b1) :
    decodeUtf8Strict (0xED :: b1 :: b2 :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  have hnot : ¬(0x80 ≤ b1 ∧ b1 ≤ 0x9F) := by omega
  simp [hnot]

theorem decodeUtf8Strict_rejects_overlong_c0_c1 {b : Nat} {rest : List Nat}
    (hOv : b = 0xC0 ∨ b = 0xC1) :
    decodeUtf8Strict (b :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  rcases hOv with rfl | rfl <;> simp

theorem decodeUtf8Strict_rejects_overlong_3byte {b1 b2 : Nat} {rest : List Nat}
    (hOv : b1 < 0xA0) :
    decodeUtf8Strict (0xE0 :: b1 :: b2 :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  have hnot : ¬(0xA0 ≤ b1 ∧ b1 ≤ 0xBF) := by omega
  simp [hnot]

theorem decodeUtf8Strict_rejects_overlong_4byte {b1 b2 b3 : Nat} {rest : List Nat}
    (hOv : b1 < 0x90) :
    decodeUtf8Strict (0xF0 :: b1 :: b2 :: b3 :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  have hnot : ¬(0x90 ≤ b1 ∧ b1 ≤ 0xBF) := by omega
  simp [hnot]

theorem decodeUtf8Strict_rejects_above_10ffff {b1 b2 b3 : Nat} {rest : List Nat}
    (hHi : 0x90 ≤ b1) :
    decodeUtf8Strict (0xF4 :: b1 :: b2 :: b3 :: rest) = .error 0 := by
  unfold decodeUtf8Strict decodeUtf8Strict.go
  have hnot : ¬(0x80 ≤ b1 ∧ b1 ≤ 0x8F) := by omega
  simp [hnot]

theorem decodeUtf8Strict_rejects_truncated_sequences :
    decodeUtf8Strict [0xC2] = .error 0 ∧
    decodeUtf8Strict [0xE2, 0x82] = .error 0 ∧
    decodeUtf8Strict [0xF0, 0x90, 0x80] = .error 0 :=
  ⟨rfl, rfl, rfl⟩

theorem decodeUtf8Strict_bad_byte_after_ascii_reports_offset :
    decodeUtf8Strict [0x41, 0x42, 0xFF] = .error 2 :=
  rfl

/-! ### Well-Typed Primitive Operations Never Produce `.internalError` -/

theorem evalBinary_int_arith_no_internalError (op : CoreBinOp) (a b : Int)
    (hOp : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod ∨ op = .intQuot ∨ op = .intRem) :
    ∀ msg, evalBinary op (.int a) (.int b) ≠ .internalError msg := by
  intro msg
  rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [evalBinary]; cases i64Add a b <;> simp [liftIntResult]
  · simp only [evalBinary]; cases i64Sub a b <;> simp [liftIntResult]
  · simp only [evalBinary]; cases i64Mul a b <;> simp [liftIntResult]
  · simp only [evalBinary]; cases i64EDiv a b <;> simp [liftIntResult]
  · simp only [evalBinary]; cases i64EMod a b <;> simp [liftIntResult]
  · simp only [evalBinary]
    split
    · simp
    · split
      · simp
      · cases checkedI64 (Int.tdiv a b) <;> simp [liftIntResult]
  · simp only [evalBinary]
    split
    · simp
    · split
      · simp
      · cases checkedI64 (Int.tmod a b) <;> simp [liftIntResult]

/-! ### Core IR Type Soundness (Progress + Preservation: Pure Well-Typed Core IR Never Hits `.internalError`) -/

/-- Strip any outer read-only borrow wrappers (matching lifetime erasure in `Eval`). -/
def stripBorrows : Ty -> Ty
  | .borrow inner => stripBorrows inner
  | other => other

@[simp] theorem stripBorrows_borrow (t : Ty) : stripBorrows (.borrow t) = stripBorrows t := rfl

@[simp] theorem stripBorrows_idem : ∀ (t : Ty), stripBorrows (stripBorrows t) = stripBorrows t
  | .borrow inner => stripBorrows_idem inner
  | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32 | .vec2 | .vec3 | .vec4
  | .bool | .char | .string | .unit | .console | .file
  | .array _ | .slice _ | .strSlice | .box _ | .arena _ | .arenaId _ | .slotMap _ | .slotId _ | .compactSlotMap _ | .compactSlotId _ | .secondaryMap _ _ | .gcArena _ | .gcId _
  | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
  | .tuple _ | .adt _ | .record _ | .fn _ _ => rfl

/-! Runtime value typing for `Eval.Val` under a `CoreProgram`, faithfully modeling lifetime erasure
    and `.unboxedWrapper` representation. -/
mutual
  inductive ValHasTyCore (prog : CoreProgram) : Val -> Ty -> Prop where
    | int (n : Int) (hRange : inI64Range n = true) : ValHasTyCore prog (.int n) .int
    | int32 (n : Int) (hRange : inI32Range n = true) : ValHasTyCore prog (.int32 n) .int32
    | uint32 (n : Nat) (hRange : n ≤ u32Max) : ValHasTyCore prog (.uint32 n) .uint32
    | uint64 (n : Nat) (hRange : n ≤ u64Max) : ValHasTyCore prog (.uint64 n) .uint64
    | byte (n : Nat) (hRange : n ≤ 255) : ValHasTyCore prog (.byte n) .byte
    | float (f : Float) (hFinite : (!f.isNaN && !f.isInf) = true) : ValHasTyCore prog (.float f) .float
    | float32 (f : Float32) (hFinite : (!f.isNaN && !f.isInf) = true) : ValHasTyCore prog (.float32 f) .float32
    | vec2 (x y : Float32) (hx : (!x.isNaN && !x.isInf) = true) (hy : (!y.isNaN && !y.isInf) = true) :
        ValHasTyCore prog (.vec2 x y) .vec2
    | vec3 (x y z : Float32) (hx : (!x.isNaN && !x.isInf) = true) (hy : (!y.isNaN && !y.isInf) = true)
        (hz : (!z.isNaN && !z.isInf) = true) : ValHasTyCore prog (.vec3 x y z) .vec3
    | vec4 (x y z w : Float32) (hx : (!x.isNaN && !x.isInf) = true) (hy : (!y.isNaN && !y.isInf) = true)
        (hz : (!z.isNaN && !z.isInf) = true) (hw : (!w.isNaN && !w.isInf) = true) : ValHasTyCore prog (.vec4 x y z w) .vec4
    | bool (b : Bool) : ValHasTyCore prog (.bool b) .bool
    | char (c : Char) : ValHasTyCore prog (.char c) .char
    | string (s : String) : ValHasTyCore prog (.string s) .string
    | unit : ValHasTyCore prog .unit .unit
    | array (es : List Val) (elem : Ty) :
        (∀ v ∈ es, ValHasTyCore prog v (stripBorrows elem)) ->
        ValHasTyCore prog (.array es) (.array elem)
    | slice (es : List Val) (elem : Ty) :
        (∀ v ∈ es, ValHasTyCore prog v (stripBorrows elem)) ->
        ValHasTyCore prog (.slice es) (.slice elem)
    | strSlice (s : String) : ValHasTyCore prog (.strSlice s) .strSlice
    | box (v : Val) (elem : Ty) :
        ValHasTyCore prog v (stripBorrows elem) ->
        ValHasTyCore prog (.box v) (.box elem)
    | arena (uid : Int) (es : List Val) (elem : Ty) :
        (∀ v ∈ es, ValHasTyCore prog v (stripBorrows elem)) ->
        ValHasTyCore prog (.arena uid es) (.arena elem)
    | arenaId (uid idx : Int) (elem : Ty) :
        ValHasTyCore prog (.arenaId uid idx) (.arenaId elem)
    | slotMap (uid : Int) (slots : List (Int × Option Val)) (freeList : List Nat) (liveLen : Nat) (elem : Ty) :
        (∀ p ∈ slots, ∀ v, p.2 = some v -> ValHasTyCore prog v (stripBorrows elem)) ->
        (∀ r ∈ freeList, ∃ g, slots[r]? = some (g, none)) ->
        freeList.Nodup ->
        ValHasTyCore prog (.slotMap uid slots freeList liveLen) (.slotMap elem)
    | slotId (uid idx gen : Int) (elem : Ty) :
        ValHasTyCore prog (.slotId uid idx gen) (.slotId elem)
    | compactSlotMap (uid : Int) (slots : List (Int × Option Val)) (freeList : List Nat) (liveLen : Nat) (elem : Ty) :
        (∀ p ∈ slots, ∀ v, p.2 = some v -> ValHasTyCore prog v (stripBorrows elem)) ->
        (∀ r ∈ freeList, ∃ g, slots[r]? = some (g, none)) ->
        freeList.Nodup ->
        ValHasTyCore prog (.compactSlotMap uid slots freeList liveLen) (.compactSlotMap elem)
    | compactSlotId (uid idx gen : Int) (elem : Ty) :
        ValHasTyCore prog (.compactSlotId uid idx gen) (.compactSlotId elem)
    | secondaryMap (uid : Int) (slots : List (Int × Option Val)) (liveLen : Nat) (keyElem valElem : Ty) :
        (∀ p ∈ slots, ∀ v, p.2 = some v -> ValHasTyCore prog v (stripBorrows valElem)) ->
        ValHasTyCore prog (.secondaryMap uid slots liveLen) (.secondaryMap keyElem valElem)
    | gcArena (uid : Int) (es : List Val) (elem : Ty) :
        (∀ v ∈ es, ValHasTyCore prog v (stripBorrows elem)) ->
        ValHasTyCore prog (.gcArena uid es) (.gcArena elem)
    | gcId (uid idx : Int) (elem : Ty) :
        ValHasTyCore prog (.gcId uid idx) (.gcId elem)
    | gcRemapFn (oldUid newUid : Int) (fwd : List (Nat × Nat)) (elem : Ty) :
        ValHasTyCore prog (.gcRemapFn oldUid newUid fwd) (.fn [.gcId elem] (.gcId elem))
    | tuple (es : List Val) (ts : List Ty) :
        ListValHasTy prog es ts ->
        ValHasTyCore prog (.tuple es) (.tuple ts)
    | record (mn : String) (mrec : MonoRecord) (fs : List Val) :
        prog.records.find? (fun r => r.monoName == mn) = some mrec ->
        ListValHasTy prog fs (mrec.fields.map Prod.snd) ->
        ValHasTyCore prog (.record mn fs) (.record mn)
    | ctorRegistered (mn : String) (madt : MonoAdt) (c : MonoCtor) (tag : Nat) (fs : List Val) :
        prog.adts.find? (fun a => a.monoName == mn) = some madt ->
        (∀ inner, madt.repr ≠ .unboxedWrapper inner) ->
        c ∈ madt.ctors ->
        c.tag = tag ->
        ListValHasTy prog fs c.fields ->
        ValHasTyCore prog (.ctor mn tag fs) (.adt mn)
    | ctorBuiltin (mn : String) (tag : Nat) (fs : List Val) :
        prog.adts.find? (fun a => a.monoName == mn) = none ->
        ValHasTyCore prog (.ctor mn tag fs) (.adt mn)
    | ctorUnboxed (mn : String) (madt : MonoAdt) (inner : Ty) (v : Val) :
        prog.adts.find? (fun a => a.monoName == mn) = some madt ->
        madt.repr = .unboxedWrapper inner ->
        ValHasTyCore prog v (stripBorrows inner) ->
        ValHasTyCore prog v (.adt mn)
    | closure (cloName : String) (clo : CoreClosureFn) (caps : List Val) :
        lookupClo cloName prog.closures = some clo ->
        ListValHasTy prog caps (clo.captures.map Prod.snd) ->
        ValHasTyCore prog (.closure cloName caps) (.fn (clo.params.map Prod.snd) clo.retTy)

  inductive ListValHasTy (prog : CoreProgram) : List Val -> List Ty -> Prop where
    | nil : ListValHasTy prog [] []
    | cons {v : Val} {vs : List Val} {t : Ty} {ts : List Ty} :
        ValHasTyCore prog v (stripBorrows t) ->
        ListValHasTy prog vs ts ->
        ListValHasTy prog (v :: vs) (t :: ts)
end

/-- `ValHasTy prog v t` holds when `v` has runtime type `stripBorrows t` (invariant under borrows). -/
def ValHasTy (prog : CoreProgram) (v : Val) (t : Ty) : Prop :=
  ValHasTyCore prog v (stripBorrows t)

/-- Outcome typing predicate: `.ok v` satisfies `ValHasTy prog v ty`, traps/OOS are allowed,
    and `.internalError` is impossible (`False`). -/
def ResultHasTy (prog : CoreProgram) (r : EvalResult) (ty : Ty) : Prop :=
  match r with
  | .ok v => ValHasTy prog v ty
  | .trap _ => True
  | .outOfSteps => True
  | .internalError _ => False

@[simp] theorem resultHasTy_ok (prog : CoreProgram) (v : Val) (ty : Ty) :
    ResultHasTy prog (.ok v) ty = ValHasTy prog v ty := rfl
@[simp] theorem resultHasTy_trap (prog : CoreProgram) (r : TrapReason) (ty : Ty) :
    ResultHasTy prog (.trap r) ty = True := rfl
@[simp] theorem resultHasTy_oos (prog : CoreProgram) (ty : Ty) :
    ResultHasTy prog .outOfSteps ty = True := rfl
@[simp] theorem resultHasTy_err (prog : CoreProgram) (m : String) (ty : Ty) :
    ResultHasTy prog (.internalError m) ty = False := rfl

theorem checkedI64_ok_eq {n m : Int} (h : checkedI64 n = .ok m) :
    m = n ∧ inI64Range m = true := by
  unfold checkedI64 at h
  split at h
  · rename_i hR
    injection h with hm; subst hm
    exact ⟨rfl, hR⟩
  · cases h

theorem liftIntResult_checkedI64_ok {n k : Int}
    (h : liftIntResult (checkedI64 n) = .ok (.int k)) :
    k = n ∧ inI64Range k = true := by
  unfold liftIntResult at h
  cases hc : checkedI64 n with
  | ok m =>
    simp only [hc, EvalResult.ok.injEq, Val.int.injEq] at h
    subst h
    exact checkedI64_ok_eq hc
  | trap _ => simp [hc] at h

theorem resultHasTy_liftIntResult {prog : CoreProgram} {r : IntResult} {ty : Ty}
    (hTy : stripBorrows ty = .int)
    (hRange : ∀ n, r = .ok n -> inI64Range n = true) :
    ResultHasTy prog (liftIntResult r) ty := by
  cases r with
  | ok n =>
    simp only [liftIntResult, resultHasTy_ok]
    unfold ValHasTy; rw [hTy]
    exact .int n (hRange n rfl)
  | trap _ => trivial

theorem resultHasTy_liftCheckedI64 {prog : CoreProgram} {n : Int} {ty : Ty}
    (hTy : stripBorrows ty = .int) :
    ResultHasTy prog (liftIntResult (checkedI64 n)) ty :=
  resultHasTy_liftIntResult hTy (fun _ h => (checkedI64_ok_eq h).2)

theorem i64Op_ok_inRange :
    (∀ a m, i64Neg a = .ok m -> inI64Range m = true) ∧
    (∀ a b m, i64Add a b = .ok m -> inI64Range m = true) ∧
    (∀ a b m, i64Sub a b = .ok m -> inI64Range m = true) ∧
    (∀ a b m, i64Mul a b = .ok m -> inI64Range m = true) ∧
    (∀ a b m, i64EDiv a b = .ok m -> inI64Range m = true) ∧
    (∀ a b m, i64EMod a b = .ok m -> inI64Range m = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a m h; exact (checkedI64_ok_eq h).2
  · intro a b m h; exact (checkedI64_ok_eq h).2
  · intro a b m h; exact (checkedI64_ok_eq h).2
  · intro a b m h; exact (checkedI64_ok_eq h).2
  · intro a b m h
    unfold i64EDiv at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact (checkedI64_ok_eq h).2
  · intro a b m h
    unfold i64EMod at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact (checkedI64_ok_eq h).2

theorem resultHasTy_checkFiniteFloat {prog : CoreProgram} {f : Float} {ty : Ty}
    (hTy : stripBorrows ty = .float) :
    ResultHasTy prog (checkFiniteFloat f) ty := by
  unfold checkFiniteFloat
  split
  · trivial
  · rename_i hNot
    have hFin : (!f.isNaN && !f.isInf) = true := by
      cases h1 : f.isNaN <;> cases h2 : f.isInf <;> simp [h1, h2] at hNot ⊢
    simp only [resultHasTy_ok]; unfold ValHasTy; rw [hTy]; exact .float f hFin

theorem checkedI32_ok_eq {n m : Int} (h : checkedI32 n = .ok m) :
    m = n ∧ inI32Range m = true := by
  unfold checkedI32 at h
  split at h
  · rename_i hR; injection h with hm; subst hm; exact ⟨rfl, hR⟩
  · cases h

theorem resultHasTy_liftInt32Result {prog : CoreProgram} {r : IntResult} {ty : Ty}
    (hTy : stripBorrows ty = .int32)
    (hRange : ∀ n, r = .ok n -> inI32Range n = true) :
    ResultHasTy prog (liftInt32Result r) ty := by
  cases r with
  | ok n =>
    simp only [liftInt32Result, resultHasTy_ok]; unfold ValHasTy; rw [hTy]
    exact .int32 n (hRange n rfl)
  | trap _ => trivial

theorem resultHasTy_liftCheckedI32 {prog : CoreProgram} {n : Int} {ty : Ty}
    (hTy : stripBorrows ty = .int32) :
    ResultHasTy prog (liftInt32Result (checkedI32 n)) ty :=
  resultHasTy_liftInt32Result hTy (fun _ h => (checkedI32_ok_eq h).2)

theorem i32Op_ok_inRange :
    (∀ a m, i32Neg a = .ok m -> inI32Range m = true) ∧
    (∀ a b m, i32Add a b = .ok m -> inI32Range m = true) ∧
    (∀ a b m, i32Sub a b = .ok m -> inI32Range m = true) ∧
    (∀ a b m, i32Mul a b = .ok m -> inI32Range m = true) ∧
    (∀ a b m, i32EDiv a b = .ok m -> inI32Range m = true) ∧
    (∀ a b m, i32EMod a b = .ok m -> inI32Range m = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a m h; exact (checkedI32_ok_eq h).2
  · intro a b m h; exact (checkedI32_ok_eq h).2
  · intro a b m h; exact (checkedI32_ok_eq h).2
  · intro a b m h; exact (checkedI32_ok_eq h).2
  · intro a b m h
    unfold i32EDiv at h; split at h
    · cases h
    · split at h
      · cases h
      · exact (checkedI32_ok_eq h).2
  · intro a b m h
    unfold i32EMod at h; split at h
    · cases h
    · split at h
      · cases h
      · exact (checkedI32_ok_eq h).2

theorem resultHasTy_checkFiniteFloat32 {prog : CoreProgram} {f : Float32} {ty : Ty}
    (hTy : stripBorrows ty = .float32) :
    ResultHasTy prog (checkFiniteFloat32 f) ty := by
  unfold checkFiniteFloat32
  split
  · trivial
  · rename_i hNot
    have hFin : (!f.isNaN && !f.isInf) = true := by
      cases h1 : f.isNaN <;> cases h2 : f.isInf <;> simp [h1, h2] at hNot ⊢
    simp only [resultHasTy_ok]; unfold ValHasTy; rw [hTy]; exact .float32 f hFin

theorem resultHasTy_checkFiniteVec2 {prog : CoreProgram} {x y : Float32} {ty : Ty}
    (hTy : stripBorrows ty = .vec2) :
    ResultHasTy prog (checkFiniteVec2 x y) ty := by
  unfold checkFiniteVec2
  split
  · trivial
  · rename_i hNot
    have hx : (!x.isNaN && !x.isInf) = true := by
      cases h1 : x.isNaN <;> cases h2 : x.isInf <;> simp [h1, h2] at hNot ⊢
    have hy : (!y.isNaN && !y.isInf) = true := by
      cases h1 : y.isNaN <;> cases h2 : y.isInf <;> simp [h1, h2] at hNot ⊢
    simp only [resultHasTy_ok]; unfold ValHasTy; rw [hTy]; exact .vec2 x y hx hy

theorem resultHasTy_checkFiniteVec3 {prog : CoreProgram} {x y z : Float32} {ty : Ty}
    (hTy : stripBorrows ty = .vec3) :
    ResultHasTy prog (checkFiniteVec3 x y z) ty := by
  unfold checkFiniteVec3
  split
  · trivial
  · rename_i hNot
    have hx : (!x.isNaN && !x.isInf) = true := by
      cases h1 : x.isNaN <;> cases h2 : x.isInf <;> simp [h1, h2] at hNot ⊢
    have hy : (!y.isNaN && !y.isInf) = true := by
      cases h1 : y.isNaN <;> cases h2 : y.isInf <;> simp [h1, h2] at hNot ⊢
    have hz : (!z.isNaN && !z.isInf) = true := by
      cases h1 : z.isNaN <;> cases h2 : z.isInf <;> simp [h1, h2] at hNot ⊢
    simp only [resultHasTy_ok]; unfold ValHasTy; rw [hTy]; exact .vec3 x y z hx hy hz

theorem resultHasTy_checkFiniteVec4 {prog : CoreProgram} {x y z w : Float32} {ty : Ty}
    (hTy : stripBorrows ty = .vec4) :
    ResultHasTy prog (checkFiniteVec4 x y z w) ty := by
  unfold checkFiniteVec4
  split
  · trivial
  · rename_i hNot
    have hx : (!x.isNaN && !x.isInf) = true := by
      cases h1 : x.isNaN <;> cases h2 : x.isInf <;> simp [h1, h2] at hNot ⊢
    have hy : (!y.isNaN && !y.isInf) = true := by
      cases h1 : y.isNaN <;> cases h2 : y.isInf <;> simp [h1, h2] at hNot ⊢
    have hz : (!z.isNaN && !z.isInf) = true := by
      cases h1 : z.isNaN <;> cases h2 : z.isInf <;> simp [h1, h2] at hNot ⊢
    have hw : (!w.isNaN && !w.isInf) = true := by
      cases h1 : w.isNaN <;> cases h2 : w.isInf <;> simp [h1, h2] at hNot ⊢
    simp only [resultHasTy_ok]; unfold ValHasTy; rw [hTy]; exact .vec4 x y z w hx hy hz hw

theorem int64_toInt_inI64Range (x : Int64) : inI64Range x.toInt = true := by
  have h1 := x.le_toInt
  have h2 := x.toInt_le
  have hMax : Int64.maxValue.toInt = 9223372036854775807 := by decide
  have hI64Min : i64Min = -9223372036854775808 := rfl
  have hI64Max : i64Max = 9223372036854775807 := rfl
  unfold inI64Range
  rw [hI64Min, hI64Max, decide_eq_true_eq]
  omega

theorem int32_toInt_inI32Range (x : Int32) : inI32Range x.toInt = true := by
  have h1 := x.le_toInt
  have h2 := x.toInt_le
  have hMax : Int32.maxValue.toInt = 2147483647 := by decide
  have hI32Min : i32Min = -2147483648 := rfl
  have hI32Max : i32Max = 2147483647 := rfl
  unfold inI32Range
  rw [hI32Min, hI32Max, decide_eq_true_eq]
  omega

theorem uint32_toNat_le_u32Max (x : UInt32) : x.toNat ≤ u32Max := by
  have h := x.toNat_lt
  have hMax : u32Max = 4294967295 := rfl
  omega

theorem uint64_toNat_le_u64Max (x : UInt64) : x.toNat ≤ u64Max := by
  have h := x.toNat_lt
  have hMax : u64Max = 18446744073709551615 := rfl
  omega

theorem uint8_toNat_le_255 (x : UInt8) : x.toNat ≤ 255 := by
  have h := x.toNat_lt
  omega

def intWidthTy : IntWidth -> Ty
  | .i64 => .int
  | .i32 => .int32
  | .u32 => .uint32
  | .u64 => .uint64
  | .u8 => .byte

def vecDimTy : Nat -> Option Ty
  | 2 => some .vec2
  | 3 => some .vec3
  | 4 => some .vec4
  | _ => none

theorem listValHasTy_length {prog : CoreProgram} {vs : List Val} {ts : List Ty}
    (h : ListValHasTy prog vs ts) : vs.length = ts.length := by
  induction vs generalizing ts with
  | nil => cases h; rfl
  | cons v vs ih =>
    cases h with
    | cons _ hrest => simp [ih hrest]

theorem listValHasTy_getElem {prog : CoreProgram} {vs : List Val} {ts : List Ty}
    {idx : Nat} {t : Ty}
    (h : ListValHasTy prog vs ts) (ht : ts[idx]? = some t) :
    ∃ v, vs[idx]? = some v ∧ ValHasTy prog v t := by
  induction vs generalizing ts idx with
  | nil => cases h; simp at ht
  | cons v vs ih =>
    cases h with
    | cons hv hrest =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht ⊢
        subst ht
        exact ⟨v, rfl, hv⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at ht ⊢
        exact ih hrest ht

theorem listValHasTy_set {prog : CoreProgram} {vs : List Val} {ts : List Ty}
    {idx : Nat} {v : Val} {t : Ty}
    (h : ListValHasTy prog vs ts) (ht : ts[idx]? = some t) (hv : ValHasTy prog v t) :
    ListValHasTy prog (vs.set idx v) ts := by
  induction vs generalizing ts idx with
  | nil => cases h; simp at ht
  | cons v0 vs ih =>
    cases h with
    | cons hv0 hrest =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
        subst ht
        exact .cons hv hrest
      | succ i =>
        simp only [List.getElem?_cons_succ] at ht
        exact .cons hv0 (ih hrest ht)

theorem mem_set_or {α : Type} {xs : List α} {idx : Nat} {x y : α}
    (h : y ∈ xs.set idx x) : y = x ∨ y ∈ xs := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (List.Mem.tail _ hm)
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hm
      · exact Or.inr (List.Mem.head _)
      · rcases ih hm with rfl | hm'
        · exact Or.inl rfl
        · exact Or.inr (List.Mem.tail _ hm')

/-- Static typing environment for Core IR variables. -/
abbrev TyEnv := List (String × Ty)

def lookupTy (name : String) : TyEnv -> Option Ty
  | [] => none
  | (k, t) :: rest => if k == name then some t else lookupTy name rest

/-- Runtime environment `env` satisfies static typing environment `Γ`. -/
def EnvHasTy (prog : CoreProgram) (env : ValEnv) (Γ : TyEnv) : Prop :=
  ∀ name t, lookupTy name Γ = some t -> ∃ v, lookupVal name env = some v ∧ ValHasTy prog v t

theorem envHasTy_nil (prog : CoreProgram) : EnvHasTy prog [] [] := by
  intro _ _ h; simp [lookupTy] at h

theorem envHasTy_cons {prog : CoreProgram} {env : ValEnv} {Γ : TyEnv}
    {name : String} {v : Val} {t : Ty}
    (hEnv : EnvHasTy prog env Γ) (hv : ValHasTy prog v t) :
    EnvHasTy prog ((name, v) :: env) ((name, t) :: Γ) := by
  intro x tx hLook
  unfold lookupTy at hLook
  unfold lookupVal
  split at hLook
  · rename_i heq
    simp only [heq, ↓reduceIte, Option.some.injEq] at hLook ⊢
    subst hLook
    exact ⟨v, rfl, hv⟩
  · rename_i hne
    simp only [hne]
    exact hEnv x tx hLook

theorem envHasTy_zip_params {prog : CoreProgram} {params : List (String × Ty)} {vals : List Val}
    (hVals : ListValHasTy prog vals (params.map Prod.snd)) :
    EnvHasTy prog ((params.map Prod.fst).zip vals) params := by
  induction params generalizing vals with
  | nil =>
    cases hVals
    exact envHasTy_nil prog
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    cases hVals with
    | cons hv hrest =>
      simp only [List.map_cons, List.zip_cons_cons]
      exact envHasTy_cons (ih hrest) hv

theorem lookupTy_append (x : String) (Γ1 Γ2 : TyEnv) :
    lookupTy x (Γ1 ++ Γ2) = match lookupTy x Γ1 with | some t => some t | none => lookupTy x Γ2 := by
  induction Γ1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [List.cons_append, lookupTy]
    split
    · rfl
    · exact ih

theorem lookupVal_append (x : String) (e1 e2 : ValEnv) :
    lookupVal x (e1 ++ e2) = match lookupVal x e1 with | some v => some v | none => lookupVal x e2 := by
  induction e1 with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, lookupVal]
    split
    · rfl
    · exact ih

theorem lookupVal_none_of_lookupTy_none {x : String} {env : ValEnv} {Γ : TyEnv}
    (hNames : env.map Prod.fst = Γ.map Prod.fst) (hNone : lookupTy x Γ = none) :
    lookupVal x env = none := by
  induction env generalizing Γ with
  | nil => rfl
  | cons p rest ih =>
    cases Γ with
    | nil => simp at hNames
    | cons g grest =>
      rcases p with ⟨k1, v1⟩
      rcases g with ⟨k2, t2⟩
      simp only [List.map_cons, List.cons.injEq] at hNames
      rcases hNames with ⟨rfl, hRest⟩
      simp only [lookupTy] at hNone
      simp only [lookupVal]
      split at hNone
      · cases hNone
      · rename_i hne
        simp only [hne]
        exact ih hRest hNone

theorem envHasTy_append {prog : CoreProgram} {env1 env2 : ValEnv} {Γ1 Γ2 : TyEnv}
    (h1 : EnvHasTy prog env1 Γ1) (h2 : EnvHasTy prog env2 Γ2)
    (hNames : env1.map Prod.fst = Γ1.map Prod.fst) :
    EnvHasTy prog (env1 ++ env2) (Γ1 ++ Γ2) := by
  intro x tx hLook
  rw [lookupTy_append] at hLook
  rw [lookupVal_append]
  cases hL1 : lookupTy x Γ1 with
  | some t1 =>
    simp only [hL1, Option.some.injEq] at hLook
    subst hLook
    rcases h1 x t1 hL1 with ⟨v, hv, hvt⟩
    simp only [hv]
    exact ⟨v, rfl, hvt⟩
  | none =>
    simp only [hL1] at hLook
    have hvNone := lookupVal_none_of_lookupTy_none hNames hL1
    simp only [hvNone]
    exact h2 x tx hLook

/-- Static typing for Core IR `Atom`s (including primitive range & finiteness invariants, `C2-S1-8`). -/
def AtomHasTy (Γ : TyEnv) : Atom -> Ty -> Prop
  | .intLit n, t => stripBorrows t = .int ∧ inI64Range n = true
  | .int32Lit n, t => stripBorrows t = .int32 ∧ inI32Range n = true
  | .uint32Lit n, t => stripBorrows t = .uint32 ∧ n ≤ u32Max
  | .uint64Lit n, t => stripBorrows t = .uint64 ∧ n ≤ u64Max
  | .byteLit n, t => stripBorrows t = .byte ∧ n ≤ 255
  | .floatLit f, t => stripBorrows t = .float ∧ (!f.isNaN && !f.isInf) = true
  | .float32Lit f, t => stripBorrows t = .float32 ∧ (!f.isNaN && !f.isInf) = true
  | .boolLit _, t => stripBorrows t = .bool
  | .charLit _, t => stripBorrows t = .char
  | .unitLit, t => stripBorrows t = .unit
  | .var name _, t => ∃ t0, lookupTy name Γ = some t0 ∧ stripBorrows t0 = stripBorrows t

theorem evalAtom_type_sound {prog : CoreProgram} {env : ValEnv} {Γ : TyEnv} {a : Atom} {t : Ty}
    (hEnv : EnvHasTy prog env Γ) (hA : AtomHasTy Γ a t) :
    ∃ v, evalAtom env a = .ok v ∧ ValHasTy prog v t := by
  cases a with
  | intLit n =>
    rcases hA with ⟨hT, hR⟩
    exact ⟨.int n, rfl, by unfold ValHasTy; rw [hT]; exact .int n hR⟩
  | int32Lit n =>
    rcases hA with ⟨hT, hR⟩
    exact ⟨.int32 n, rfl, by unfold ValHasTy; rw [hT]; exact .int32 n hR⟩
  | uint32Lit n =>
    rcases hA with ⟨hT, hR⟩
    exact ⟨.uint32 n, rfl, by unfold ValHasTy; rw [hT]; exact .uint32 n hR⟩
  | uint64Lit n =>
    rcases hA with ⟨hT, hR⟩
    exact ⟨.uint64 n, rfl, by unfold ValHasTy; rw [hT]; exact .uint64 n hR⟩
  | byteLit n =>
    rcases hA with ⟨hT, hR⟩
    exact ⟨.byte n, rfl, by unfold ValHasTy; rw [hT]; exact .byte n hR⟩
  | floatLit f =>
    rcases hA with ⟨hT, hF⟩
    exact ⟨.float f, rfl, by unfold ValHasTy; rw [hT]; exact .float f hF⟩
  | float32Lit f =>
    rcases hA with ⟨hT, hF⟩
    exact ⟨.float32 f, rfl, by unfold ValHasTy; rw [hT]; exact .float32 f hF⟩
  | boolLit b => exact ⟨.bool b, rfl, by unfold ValHasTy; rw [hA]; exact .bool b⟩
  | charLit c => exact ⟨.char c, rfl, by unfold ValHasTy; rw [hA]; exact .char c⟩
  | unitLit => exact ⟨.unit, rfl, by unfold ValHasTy; rw [hA]; exact .unit⟩
  | var name _ =>
    rcases hA with ⟨t0, hLook, hEq⟩
    rcases hEnv name t0 hLook with ⟨v, hvLook, hvTy⟩
    refine ⟨v, by simp [evalAtom, hvLook], ?_⟩
    unfold ValHasTy at hvTy ⊢
    rw [← hEq]
    exact hvTy

inductive ListAtomHasTy (Γ : TyEnv) : List Atom -> List Ty -> Prop where
  | nil : ListAtomHasTy Γ [] []
  | cons {a : Atom} {as : List Atom} {t : Ty} {ts : List Ty} :
      AtomHasTy Γ a t ->
      ListAtomHasTy Γ as ts ->
      ListAtomHasTy Γ (a :: as) (t :: ts)

theorem listAtomHasTy_length {Γ : TyEnv} {as : List Atom} {ts : List Ty}
    (h : ListAtomHasTy Γ as ts) : as.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem evalAtoms_type_sound {prog : CoreProgram} {env : ValEnv} {Γ : TyEnv}
    {as : List Atom} {ts : List Ty}
    (hEnv : EnvHasTy prog env Γ) (hAs : ListAtomHasTy Γ as ts) :
    ∃ vs, evalAtoms env as [] = .ok vs ∧ ListValHasTy prog vs ts := by
  have hGen : ∀ acc accTs, ListValHasTy prog acc.reverse accTs ->
      ∃ vs, evalAtoms env as acc = .ok vs ∧ ListValHasTy prog vs (accTs ++ ts) := by
    induction hAs with
    | nil =>
      intro acc accTs hAcc
      exact ⟨acc.reverse, rfl, by simpa using hAcc⟩
    | cons ha hrest ih =>
      rename_i a as0 t0 ts0
      intro acc accTs hAcc
      rcases evalAtom_type_sound hEnv ha with ⟨v, hvEval, hvTy⟩
      have hNextAcc : ListValHasTy prog (v :: acc).reverse (accTs ++ [t0]) := by
        simp only [List.reverse_cons]
        have hAppend : ∀ (l1 : List Val) (t1 : List Ty),
            ListValHasTy prog l1 t1 ->
            ListValHasTy prog (l1 ++ [v]) (t1 ++ [t0]) := by
          intro l1
          induction l1 with
          | nil => intro t1 hl; cases hl; exact .cons hvTy .nil
          | cons x xs ihx =>
            intro t1 hl
            cases hl with
            | cons hx hr => exact .cons hx (ihx _ hr)
        exact hAppend _ _ hAcc
      rcases ih (v :: acc) (accTs ++ [t0]) hNextAcc with ⟨vs, hEval, hVs⟩
      refine ⟨vs, ?_, ?_⟩
      · unfold evalAtoms; rw [hvEval]; exact hEval
      · simpa [List.append_assoc] using hVs
  rcases hGen [] [] .nil with ⟨vs, hEv, hVs⟩
  exact ⟨vs, hEv, by simpa using hVs⟩

/-- Helper asserting a built-in ADT (if registered in `prog.adts`) has a specific non-unboxed constructor shape. -/
def AdtHasCtor (prog : CoreProgram) (mn : String) (tag : Nat) (fields : List Ty) : Prop :=
  ∀ madt, prog.adts.find? (fun a => a.monoName == mn) = some madt ->
    (∀ inner, madt.repr ≠ .unboxedWrapper inner) ∧
    ∃ c ∈ madt.ctors, c.tag = tag ∧ c.fields = fields

theorem valHasTy_ctor_of_adtHasCtor {prog : CoreProgram} {mn : String} {tag : Nat}
    {fs : List Val} {fts : List Ty}
    (hAdt : AdtHasCtor prog mn tag fts) (hFs : ListValHasTy prog fs fts) :
    ValHasTy prog (.ctor mn tag fs) (.adt mn) := by
  unfold ValHasTy; simp only [stripBorrows]
  cases hFind : prog.adts.find? (fun a => a.monoName == mn) with
  | none => exact .ctorBuiltin mn tag fs hFind
  | some madt =>
    rcases hAdt madt hFind with ⟨hNotUnbox, c, hcIn, hcTag, hcFields⟩
    exact .ctorRegistered mn madt c tag fs hFind hNotUnbox hcIn hcTag (hcFields ▸ hFs)

/-- `Ordering` constructor validity for `ordVal`. -/
def OrderingValid (prog : CoreProgram) : Prop :=
  AdtHasCtor prog "Ordering" 0 [] ∧
  AdtHasCtor prog "Ordering" 1 [] ∧
  AdtHasCtor prog "Ordering" 2 []

theorem valHasTy_ordVal {prog : CoreProgram} (hOrd : OrderingValid prog) (cmp : Int) :
    ValHasTy prog (ordVal cmp) (.adt "Ordering") := by
  unfold ordVal
  split
  · exact valHasTy_ctor_of_adtHasCtor hOrd.1 .nil
  · split
    · exact valHasTy_ctor_of_adtHasCtor hOrd.2.1 .nil
    · exact valHasTy_ctor_of_adtHasCtor hOrd.2.2 .nil

/-- Static typing for pure Core IR unary operators (all non-IO/concurrency unary ops). -/
def PureUnOpHasTy (prog : CoreProgram) (op : CoreUnOp) (argTy resTy : Ty) : Prop :=
  match op with
  | .neg => stripBorrows argTy = .int ∧ stripBorrows resTy = .int
  | .not => stripBorrows argTy = .bool ∧ stripBorrows resTy = .bool
  | .assertCond => stripBorrows argTy = .bool ∧ stripBorrows resTy = .unit
  | .intConst w _ => stripBorrows resTy = intWidthTy w
  | .intBitNot w => stripBorrows argTy = intWidthTy w ∧ stripBorrows resTy = intWidthTy w
  | .intCountOnes w | .intLeadingZeros w | .intTrailingZeros w =>
    stripBorrows argTy = intWidthTy w ∧ stripBorrows resTy = .int
  | .int32Neg => stripBorrows argTy = .int32 ∧ stripBorrows resTy = .int32
  | .int32FromInt =>
    stripBorrows argTy = .int ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.int32]
  | .int32ToInt => stripBorrows argTy = .int32 ∧ stripBorrows resTy = .int
  | .int32WrapFromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .int32
  | .int32FromUInt32 => stripBorrows argTy = .uint32 ∧ stripBorrows resTy = .int32
  | .uint32FromInt =>
    stripBorrows argTy = .int ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.uint32]
  | .uint32ToInt => stripBorrows argTy = .uint32 ∧ stripBorrows resTy = .int
  | .uint32WrapFromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .uint32
  | .uint32FromInt32 => stripBorrows argTy = .int32 ∧ stripBorrows resTy = .uint32
  | .uint64FromInt =>
    stripBorrows argTy = .int ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.uint64]
  | .uint64ToInt =>
    stripBorrows argTy = .uint64 ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.int]
  | .uint64WrapFromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .uint64
  | .uint64WrapToInt => stripBorrows argTy = .uint64 ∧ stripBorrows resTy = .int
  | .floatNeg | .floatAbs | .floatSqrt => stripBorrows argTy = .float ∧ stripBorrows resTy = .float
  | .floatFromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .float
  | .floatToFloat32 => stripBorrows argTy = .float ∧ stripBorrows resTy = .float32
  | .floatToInt =>
    stripBorrows argTy = .float ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.int]
  | .floatToBits => stripBorrows argTy = .float ∧ stripBorrows resTy = .uint64
  | .floatFromBits =>
    stripBorrows argTy = .uint64 ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.float]
  | .float32Neg | .float32Abs | .float32Sqrt => stripBorrows argTy = .float32 ∧ stripBorrows resTy = .float32
  | .float32FromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .float32
  | .float32ToFloat => stripBorrows argTy = .float32 ∧ stripBorrows resTy = .float
  | .float32ToInt =>
    stripBorrows argTy = .float32 ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.int]
  | .float32ToBits => stripBorrows argTy = .float32 ∧ stripBorrows resTy = .uint32
  | .float32FromBits =>
    stripBorrows argTy = .uint32 ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.float32]
  | .floatMathUn false _ => stripBorrows argTy = .float ∧ stripBorrows resTy = .float
  | .floatMathUn true _ => stripBorrows argTy = .float32 ∧ stripBorrows resTy = .float32
  | .vecNeg dim => ∃ vt, vecDimTy dim = some vt ∧ stripBorrows argTy = vt ∧ stripBorrows resTy = vt
  | .vecLength dim => ∃ vt, vecDimTy dim = some vt ∧ stripBorrows argTy = vt ∧ stripBorrows resTy = .float32
  | .vecProj dim idx => ∃ vt, vecDimTy dim = some vt ∧ idx < dim ∧ stripBorrows argTy = vt ∧ stripBorrows resTy = .float32
  | .byteToInt => stripBorrows argTy = .byte ∧ stripBorrows resTy = .int
  | .byteWrapFromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .byte
  | .byteFromInt =>
    stripBorrows argTy = .int ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.byte]
  | .charToInt => stripBorrows argTy = .char ∧ stripBorrows resTy = .int
  | .charFromInt =>
    stripBorrows argTy = .int ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.char]
  | .stringLength => stripBorrows argTy = .string ∧ stripBorrows resTy = .int
  | .stringFromInt => stripBorrows argTy = .int ∧ stripBorrows resTy = .string
  | .stringFromFloat => stripBorrows argTy = .float ∧ stripBorrows resTy = .string
  | .floatParse =>
    stripBorrows argTy = .strSlice ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.float]
  | .stringFromUtf8 =>
    (∃ e, stripBorrows argTy = .array e ∧ stripBorrows e = .byte) ∧
    ∃ mn, resTy = .adt mn ∧ AdtHasCtor prog mn 0 [.int] ∧ AdtHasCtor prog mn 1 [.string]
  | .stringFromUtf8Lossy =>
    (∃ e, stripBorrows argTy = .array e ∧ stripBorrows e = .byte) ∧ stripBorrows resTy = .string
  | .arrayLength => (∃ e, stripBorrows argTy = .array e) ∧ stripBorrows resTy = .int
  | .arrayAsSlice => ∃ e, stripBorrows argTy = .array e ∧ stripBorrows resTy = .slice e
  | .sliceLen => (∃ e, stripBorrows argTy = .slice e) ∧ stripBorrows resTy = .int
  | .sliceToArray => ∃ e, stripBorrows argTy = .slice e ∧ stripBorrows resTy = .array e
  | .stringAsSlice => stripBorrows argTy = .string ∧ stripBorrows resTy = .strSlice
  | .stringAsBytes => stripBorrows argTy = .string ∧ ∃ e, stripBorrows resTy = .slice e ∧ stripBorrows e = .byte
  | .stringToBytes => stripBorrows argTy = .string ∧ ∃ e, stripBorrows resTy = .array e ∧ stripBorrows e = .byte
  | .strSliceLen => stripBorrows argTy = .strSlice ∧ stripBorrows resTy = .int
  | .strSliceToString => stripBorrows argTy = .strSlice ∧ stripBorrows resTy = .string
  | .strSliceAsBytes => stripBorrows argTy = .strSlice ∧ ∃ e, stripBorrows resTy = .slice e ∧ stripBorrows e = .byte
  | .strSliceToBytes => stripBorrows argTy = .strSlice ∧ ∃ e, stripBorrows resTy = .array e ∧ stripBorrows e = .byte
  | .boxNew => ∃ e, stripBorrows argTy = stripBorrows e ∧ stripBorrows resTy = .box e
  | .boxUnbox | .boxGet => ∃ e, stripBorrows argTy = .box e ∧ stripBorrows resTy = stripBorrows e
  | .arenaNew => ∃ e, stripBorrows resTy = .arena e
  | .arenaLen => (∃ e, stripBorrows argTy = .arena e) ∧ stripBorrows resTy = .int
  | .arenaIdIndex => (∃ e, stripBorrows argTy = .arenaId e) ∧ stripBorrows resTy = .int
  | .slotMapNew => ∃ e, stripBorrows resTy = .slotMap e
  | .slotMapLen => (∃ e, stripBorrows argTy = .slotMap e) ∧ stripBorrows resTy = .int
  | .compactSlotMapNew => ∃ e, stripBorrows resTy = .compactSlotMap e
  | .compactSlotMapLen => (∃ e, stripBorrows argTy = .compactSlotMap e) ∧ stripBorrows resTy = .int
  | .secMapNew => ∃ k v, stripBorrows argTy = .slotMap k ∧ stripBorrows resTy = .secondaryMap k v
  | .secMapLen => (∃ k v, stripBorrows argTy = .secondaryMap k v) ∧ stripBorrows resTy = .int
  | .secMapClear => ∃ k v, stripBorrows argTy = .secondaryMap k v ∧ stripBorrows resTy = .secondaryMap k v
  | .compactSecMapNew => ∃ k v, stripBorrows argTy = .compactSlotMap k ∧ stripBorrows resTy = .secondaryMap k v
  | .gcArenaNew => ∃ e, stripBorrows resTy = .gcArena e
  | .gcArenaLen => (∃ e, stripBorrows argTy = .gcArena e) ∧ stripBorrows resTy = .int
  | .gcIdIndex => (∃ e, stripBorrows argTy = .gcId e) ∧ stripBorrows resTy = .int
  | .hashScalar =>
    (stripBorrows argTy = .int ∨ stripBorrows argTy = .int32 ∨ stripBorrows argTy = .uint32 ∨
     stripBorrows argTy = .uint64 ∨ stripBorrows argTy = .byte ∨ stripBorrows argTy = .bool ∨
     stripBorrows argTy = .char ∨ stripBorrows argTy = .unit ∨ stripBorrows argTy = .float ∨
     stripBorrows argTy = .float32 ∨ stripBorrows argTy = .vec2 ∨ stripBorrows argTy = .vec3 ∨
     stripBorrows argTy = .vec4 ∨ (∃ e, stripBorrows argTy = .arenaId e) ∨
     (∃ e, stripBorrows argTy = .slotId e) ∨ (∃ e, stripBorrows argTy = .compactSlotId e) ∨
     (∃ e, stripBorrows argTy = .gcId e)) ∧
    stripBorrows resTy = .uint64
  | .hashString => stripBorrows argTy = .string ∧ stripBorrows resTy = .uint64
  | .hashStrSlice => stripBorrows argTy = .strSlice ∧ stripBorrows resTy = .uint64
  | .debugScalar => stripBorrows resTy = .string
  | .consoleReadLine | .fileOpenWrite | .fileOpenAppend | .fileOpenRead | .fileReadAll | .fileReadBytes | .fileClose
  | .fileExists | .fileRemove | .fileSync | .fileSize | .fileLock | .fileUnlock | .dirList | .dirCreateAll | .dirRemoveAll
  | .processArgs | .envGet | .timeNowMs | .timeMonotonicMs | .timeMonotonicNs | .timeSleepMs
  | .chanNew | .chanCloneSender | .chanCloseSender | .chanRecv | .chanTryRecv | .chanCloseReceiver
  | .oneshotNew | .oneshotRecv
  | .reqChanNew | .reqChanCloneSender | .reqChanCloseSender | .reqChanAccept | .reqChanCloseReceiver
  | .cancelNew | .cancelCloneToken | .cancelTrigger | .cancelCloseTrigger | .cancelIsCancelled | .cancelCloseToken
  | .crashSnapOpen | .crashSnapClose
  | .signalInstallInterrupt | .signalWasInterrupted | .signalClearInterrupt | .osRandomBytes => False

theorem evalUnary_type_sound {prog : CoreProgram} {op : CoreUnOp} {v : Val} {argTy resTy : Ty} {ids : ContainerIds}
    (hv : ValHasTy prog v argTy) (hOp : PureUnOpHasTy prog op argTy resTy) :
    ResultHasTy prog (evalUnary op v resTy ids) resTy := by
  unfold ValHasTy at hv
  cases op with
  | neg =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ => exact resultHasTy_liftIntResult hR (i64Op_ok_inRange.1 n)
  | not =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | bool b => exact by simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .bool (!b)
  | assertCond =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | bool b =>
      cases b
      · trivial
      · simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .unit
  | intConst w isMax =>
    cases w <;> cases isMax <;> (
      simp only [PureUnOpHasTy, intWidthTy] at hOp
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hOp]
      first
      | exact .int _ (by decide)
      | exact .int32 _ (by decide)
      | exact .uint32 _ (by decide)
      | exact .uint64 _ (by decide)
      | exact .byte _ (by decide))
  | intBitNot w =>
    cases w <;> (
      rcases hOp with ⟨hA, hR⟩; simp only [intWidthTy] at hA hR; rw [hA] at hv; cases hv
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      first
      | exact .int _ (int64_toInt_inI64Range _)
      | exact .int32 _ (int32_toInt_inI32Range _)
      | exact .uint32 _ (uint32_toNat_le_u32Max _)
      | exact .uint64 _ (uint64_toNat_le_u64Max _)
      | exact .byte _ (uint8_toNat_le_255 _))
  | intCountOnes w =>
    have hLe : ∀ k u acc, bitCountOnes.go k u acc ≤ acc + k := by
      intro k; induction k with
      | zero => intro u acc; simp [bitCountOnes.go]
      | succ k' ih => intro u acc; simp only [bitCountOnes.go]; have := ih (u / 2) (acc + u % 2); omega
    have hIn : ∀ k u, k ≤ 64 -> inI64Range (Int.ofNat (bitCountOnes k u)) = true := by
      intro k u hk
      have hb := hLe k u 0
      have hMin : i64Min = -9223372036854775808 := rfl
      have hMax : i64Max = 9223372036854775807 := rfl
      unfold bitCountOnes inI64Range; rw [hMin, hMax, Int.ofNat_eq_natCast, decide_eq_true_eq]; omega
    cases w <;> (
      rcases hOp with ⟨hA, hR⟩; simp only [intWidthTy] at hA; rw [hA] at hv; cases hv
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .int _ (hIn _ _ (by decide)))
  | intLeadingZeros w =>
    have hLe : ∀ k u acc, bitLeadingZeros.go u k acc ≤ acc + k := by
      intro k; induction k with
      | zero => intro u acc; simp [bitLeadingZeros.go]
      | succ k' ih => intro u acc; simp only [bitLeadingZeros.go]; split; omega; have := ih u (acc + 1); omega
    have hIn : ∀ k u, k ≤ 64 -> inI64Range (Int.ofNat (bitLeadingZeros k u)) = true := by
      intro k u hk
      have hb := hLe k u 0
      have hMin : i64Min = -9223372036854775808 := rfl
      have hMax : i64Max = 9223372036854775807 := rfl
      unfold bitLeadingZeros inI64Range; rw [hMin, hMax, Int.ofNat_eq_natCast, decide_eq_true_eq]; omega
    cases w <;> (
      rcases hOp with ⟨hA, hR⟩; simp only [intWidthTy] at hA; rw [hA] at hv; cases hv
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .int _ (hIn _ _ (by decide)))
  | intTrailingZeros w =>
    have hLe : ∀ k u acc, bitTrailingZeros.go k u acc ≤ acc + k := by
      intro k; induction k with
      | zero => intro u acc; simp [bitTrailingZeros.go]
      | succ k' ih => intro u acc; simp only [bitTrailingZeros.go]; split; omega; have := ih (u / 2) (acc + 1); omega
    have hIn : ∀ k u, k ≤ 64 -> inI64Range (Int.ofNat (bitTrailingZeros k u)) = true := by
      intro k u hk
      have hb := hLe k u 0
      have hMin : i64Min = -9223372036854775808 := rfl
      have hMax : i64Max = 9223372036854775807 := rfl
      unfold bitTrailingZeros inI64Range; rw [hMin, hMax, Int.ofNat_eq_natCast, decide_eq_true_eq]; omega
    cases w <;> (
      rcases hOp with ⟨hA, hR⟩; simp only [intWidthTy] at hA; rw [hA] at hv; cases hv
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .int _ (hIn _ _ (by decide)))
  | int32Neg =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int32 n _ => exact resultHasTy_liftInt32Result hR (i32Op_ok_inRange.1 n)
  | int32FromInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary]; split
      · rename_i hIn
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.int32 n hIn) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | int32ToInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int32 n hIn =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      refine .int n ?_
      have h1 : i32Min = -2147483648 := rfl
      have h2 : i32Max = 2147483647 := rfl
      have h3 : i64Min = -9223372036854775808 := rfl
      have h4 : i64Max = 9223372036854775807 := rfl
      unfold inI32Range at hIn; rw [h1, h2, decide_eq_true_eq] at hIn
      unfold inI64Range; rw [h3, h4, decide_eq_true_eq]; omega
  | int32WrapFromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .int32 _ (int32_toInt_inI32Range _)
  | int32FromUInt32 =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | uint32 n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .int32 _ (int32_toInt_inI32Range _)
  | uint32FromInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary]; split
      · rename_i hCond
        have hLe : n.toNat ≤ u32Max := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hCond; omega
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.uint32 n.toNat hLe) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | uint32ToInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | uint32 n hLe =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      refine .int (Int.ofNat n) ?_
      have hMaxU : u32Max = 4294967295 := rfl
      have hMin : i64Min = -9223372036854775808 := rfl
      have hMax : i64Max = 9223372036854775807 := rfl
      unfold inI64Range; rw [hMin, hMax, Int.ofNat_eq_natCast, decide_eq_true_eq]; omega
  | uint32WrapFromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .uint32 _ (uint32_toNat_le_u32Max _)
  | uint32FromInt32 =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int32 n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .uint32 _ (uint32_toNat_le_u32Max _)
  | uint64FromInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | int n hIn =>
      simp only [evalUnary]; split
      · rename_i hGe
        have hLe : n.toNat ≤ u64Max := by
          have hMaxI : i64Max = 9223372036854775807 := rfl
          have hMaxU : u64Max = 18446744073709551615 := rfl
          unfold inI64Range at hIn; rw [hMaxI, decide_eq_true_eq] at hIn; omega
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.uint64 n.toNat hLe) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | uint64ToInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | uint64 n _ =>
      simp only [evalUnary]; split
      · rename_i hLe
        have hIn : inI64Range (Int.ofNat n) = true := by
          have hMin : i64Min = -9223372036854775808 := rfl
          have hMax : i64Max = 9223372036854775807 := rfl
          unfold inI64Range; rw [hMin, hMax, Int.ofNat_eq_natCast, decide_eq_true_eq]
          rw [hMax, Int.ofNat_eq_natCast] at hLe; omega
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.int (Int.ofNat n) hIn) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | uint64WrapFromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .uint64 _ (uint64_toNat_le_u64Max _)
  | uint64WrapToInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | uint64 n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .int _ (int64_toInt_inI64Range _)
  | floatNeg =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float f _ => exact resultHasTy_checkFiniteFloat hR
  | floatAbs =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float f _ => exact resultHasTy_checkFiniteFloat hR
  | floatSqrt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float f _ =>
      simp only [evalUnary]; split
      · trivial
      · exact resultHasTy_checkFiniteFloat hR
  | floatFromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ => exact resultHasTy_checkFiniteFloat hR
  | floatToFloat32 =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float f _ => exact resultHasTy_checkFiniteFloat32 hR
  | floatToInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | float f _ =>
      simp only [evalUnary]; split
      · exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.int _ (int64_toInt_inI64Range _)) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | floatToBits =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float f _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .uint64 _ (uint64_toNat_le_u64Max _)
  | floatFromBits =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | uint64 n _ =>
      simp only [evalUnary]; split
      · rename_i hFin
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.float _ hFin) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | float32Neg =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float32 f _ => exact resultHasTy_checkFiniteFloat32 hR
  | float32Abs =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float32 f _ => exact resultHasTy_checkFiniteFloat32 hR
  | float32Sqrt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float32 f _ =>
      simp only [evalUnary]; split
      · trivial
      · exact resultHasTy_checkFiniteFloat32 hR
  | float32FromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ => exact resultHasTy_checkFiniteFloat32 hR
  | float32ToFloat =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float32 f _ => exact resultHasTy_checkFiniteFloat hR
  | float32ToInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | float32 f _ =>
      simp only [evalUnary]; split
      · exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.int _ (int64_toInt_inI64Range _)) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | float32ToBits =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float32 f _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .uint32 _ (uint32_toNat_le_u32Max _)
  | float32FromBits =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | uint32 n _ =>
      simp only [evalUnary]; split
      · rename_i hFin
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.float32 _ hFin) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | floatMathUn isF32 mop =>
    cases isF32
    · rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
      | float f _ => exact resultHasTy_checkFiniteFloat hR
    · rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
      | float32 f _ => exact resultHasTy_checkFiniteFloat32 hR
  | vecNeg dim =>
    rcases hOp with ⟨vt, hDim, hA, hR⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv; exact resultHasTy_checkFiniteVec2 hR
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv; exact resultHasTy_checkFiniteVec3 hR
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv; exact resultHasTy_checkFiniteVec4 hR
  | vecLength dim =>
    rcases hOp with ⟨vt, hDim, hA, hR⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv; exact resultHasTy_checkFiniteFloat32 hR
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv; exact resultHasTy_checkFiniteFloat32 hR
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv; exact resultHasTy_checkFiniteFloat32 hR
  | vecProj dim idx =>
    rcases hOp with ⟨vt, hDim, hIdx, hA, hR⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv with
      | vec2 x y hx hy =>
        match idx, hIdx with
        | 0, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 x hx
        | 1, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 y hy
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv with
      | vec3 x y z hx hy hz =>
        match idx, hIdx with
        | 0, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 x hx
        | 1, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 y hy
        | 2, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 z hz
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hA] at hv; cases hv with
      | vec4 x y z w hx hy hz hw =>
        match idx, hIdx with
        | 0, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 x hx
        | 1, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 y hy
        | 2, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 z hz
        | 3, _ => simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .float32 w hw
  | byteToInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | byte n hB =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      refine .int (Int.ofNat n) ?_
      have hMin : i64Min = -9223372036854775808 := rfl
      have hMax : i64Max = 9223372036854775807 := rfl
      unfold inI64Range
      rw [hMin, hMax, Int.ofNat_eq_natCast]
      simp only [decide_eq_true_eq]
      omega
  | byteWrapFromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .byte _ (uint8_toNat_le_255 _)
  | byteFromInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary]; split
      · rename_i hCond
        have hLe : n.toNat ≤ 255 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          omega
        exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.byte n.toNat hLe) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | charToInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | char c =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      refine .int (Int.ofNat c.toNat) ?_
      have hC : c.toNat < 0x110000 := by
        have hV := c.valid
        rcases hV with h1 | ⟨_, h2⟩
        · have : c.val.toNat < 0xd800 := h1
          exact Nat.lt_trans this (by decide)
        · exact h2
      have hMin : i64Min = -9223372036854775808 := rfl
      have hMax : i64Max = 9223372036854775807 := rfl
      unfold inI64Range
      rw [hMin, hMax, Int.ofNat_eq_natCast]
      simp only [decide_eq_true_eq]
      omega
  | charFromInt =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | int n _ =>
      simp only [evalUnary]; split
      · exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.char (Char.ofNat n.toNat)) .nil)
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | stringLength =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | string s => exact resultHasTy_liftCheckedI64 hR
  | stringFromInt =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | int n _ => exact by simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .string (toString n)
  | stringFromFloat =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | float f _ => exact by simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .string (formatFiniteFloat f)
  | floatParse =>
    rcases hOp with ⟨hA, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | strSlice s =>
      simp only [evalUnary]
      split
      · rename_i f _
        split
        · rename_i hFin
          exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.float f hFin) .nil)
        · exact valHasTy_ctor_of_adtHasCtor h0 .nil
      · exact valHasTy_ctor_of_adtHasCtor h0 .nil
  | stringFromUtf8 =>
    rcases hOp with ⟨⟨e, hA, hE⟩, mn, rfl, h0, h1⟩; rw [hA] at hv; cases hv with
    | array es _ hElems =>
      have hBytes : ∃ bs, evalUnary.toBytes es = some bs := by
        induction es with
        | nil => exact ⟨[], rfl⟩
        | cons x xs ih =>
          have hx := hElems x (List.Mem.head _)
          rw [hE] at hx
          cases hx with
          | byte b _ =>
            rcases ih (fun y hy => hElems y (List.Mem.tail _ hy)) with ⟨bs, hbs⟩
            exact ⟨b :: bs, by simp [evalUnary.toBytes, hbs]⟩
      rcases hBytes with ⟨bs, hbs⟩
      simp only [evalUnary, hbs]
      cases decodeUtf8Strict bs with
      | ok s => exact valHasTy_ctor_of_adtHasCtor h1 (.cons (.string s) .nil)
      | error idx =>
        dsimp only
        cases hc : checkedI64 (Int.ofNat idx) with
        | ok idx64 =>
          exact valHasTy_ctor_of_adtHasCtor h0 (.cons (.int idx64 (checkedI64_ok_eq hc).2) .nil)
        | trap _ => trivial
  | stringFromUtf8Lossy =>
    rcases hOp with ⟨⟨e, hA, hE⟩, hR⟩; rw [hA] at hv; cases hv with
    | array es _ hElems =>
      have hBytes : ∃ bs, evalUnary.toBytesL es = some bs := by
        induction es with
        | nil => exact ⟨[], rfl⟩
        | cons x xs ih =>
          have hx := hElems x (List.Mem.head _)
          rw [hE] at hx
          cases hx with
          | byte b _ =>
            rcases ih (fun y hy => hElems y (List.Mem.tail _ hy)) with ⟨bs, hbs⟩
            exact ⟨b :: bs, by simp [evalUnary.toBytesL, hbs]⟩
      rcases hBytes with ⟨bs, hbs⟩
      simp only [evalUnary, hbs, resultHasTy_ok]
      unfold ValHasTy; rw [hR]; exact .string _
  | arrayLength =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | array es _ _ => exact resultHasTy_liftCheckedI64 hR
  | arrayAsSlice =>
    rcases hOp with ⟨e, hA, hR⟩; rw [hA] at hv; cases hv with
    | array es _ hElems =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .slice es e hElems
  | sliceLen =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | slice es _ _ => exact resultHasTy_liftCheckedI64 hR
  | sliceToArray =>
    rcases hOp with ⟨e, hA, hR⟩; rw [hA] at hv; cases hv with
    | slice es _ hElems =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .array es e hElems
  | stringAsSlice =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | string s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .strSlice s
  | stringAsBytes =>
    rcases hOp with ⟨hA, e, hR, hE⟩; rw [hA] at hv; cases hv with
    | string s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      apply ValHasTyCore.slice
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      rw [hE]; exact .byte b.toNat (uint8_toNat_le_255 b)
  | stringToBytes =>
    rcases hOp with ⟨hA, e, hR, hE⟩; rw [hA] at hv; cases hv with
    | string s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      apply ValHasTyCore.array
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      rw [hE]; exact .byte b.toNat (uint8_toNat_le_255 b)
  | strSliceLen =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | strSlice s => exact resultHasTy_liftCheckedI64 hR
  | strSliceToString =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | strSlice s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .string s
  | strSliceAsBytes =>
    rcases hOp with ⟨hA, e, hR, hE⟩; rw [hA] at hv; cases hv with
    | strSlice s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      apply ValHasTyCore.slice
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      rw [hE]; exact .byte b.toNat (uint8_toNat_le_255 b)
  | strSliceToBytes =>
    rcases hOp with ⟨hA, e, hR, hE⟩; rw [hA] at hv; cases hv with
    | strSlice s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      apply ValHasTyCore.array
      intro x hx
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      rw [hE]; exact .byte b.toNat (uint8_toNat_le_255 b)
  | boxNew =>
    rcases hOp with ⟨e, hA, hR⟩; rw [hA] at hv
    simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
    exact .box v e hv
  | boxUnbox | boxGet =>
    rcases hOp with ⟨e, hA, hR⟩; rw [hA] at hv; cases hv with
    | box inner _ hInner =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact hInner
  | arenaNew =>
    rcases hOp with ⟨e, hR⟩
    simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .arena _ [] e (fun _ h => by cases h)
  | arenaLen =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | arena _ es _ _ => exact resultHasTy_liftCheckedI64 hR
  | arenaIdIndex =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | arenaId _ idx _ => exact resultHasTy_liftCheckedI64 hR
  | slotMapNew =>
    rcases hOp with ⟨e, hR⟩
    simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .slotMap _ [] [] 0 e (fun _ h => by cases h) (fun _ h => by cases h) List.nodup_nil
  | slotMapLen =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | slotMap _ _ _ liveLen _ _ _ _ => exact resultHasTy_liftCheckedI64 hR
  | compactSlotMapNew =>
    rcases hOp with ⟨e, hR⟩
    simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .compactSlotMap _ [] [] 0 e (fun _ h => by cases h) (fun _ h => by cases h) List.nodup_nil
  | compactSlotMapLen =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | compactSlotMap _ _ _ liveLen _ _ _ _ => exact resultHasTy_liftCheckedI64 hR
  | secMapNew =>
    rcases hOp with ⟨k, valTy, hA, hR⟩; rw [hA] at hv; cases hv with
    | slotMap uid _ _ _ _ _ _ _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .secondaryMap uid [] 0 k valTy (fun _ h => by cases h)
  | secMapLen =>
    rcases hOp with ⟨⟨k, valTy, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | secondaryMap _ _ liveLen _ _ _ => exact resultHasTy_liftCheckedI64 hR
  | secMapClear =>
    rcases hOp with ⟨k, valTy, hA, hR⟩; rw [hA] at hv; cases hv with
    | secondaryMap uid slots _ _ _ _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      refine .secondaryMap uid (slots.map (fun (g, _) => (g, none))) 0 k valTy ?_
      intro p hp v hvEq
      rcases List.mem_map.mp hp with ⟨⟨g, _⟩, _, hEq⟩
      cases hEq
      cases hvEq
  | compactSecMapNew =>
    rcases hOp with ⟨k, valTy, hA, hR⟩; rw [hA] at hv; cases hv with
    | compactSlotMap uid _ _ _ _ _ _ _ =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      exact .secondaryMap uid [] 0 k valTy (fun _ h => by cases h)
  | gcArenaNew =>
    rcases hOp with ⟨e, hR⟩
    simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .gcArena _ [] e (fun _ h => by cases h)
  | gcArenaLen =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | gcArena _ es _ _ => exact resultHasTy_liftCheckedI64 hR
  | gcIdIndex =>
    rcases hOp with ⟨⟨e, hA⟩, hR⟩; rw [hA] at hv; cases hv with
    | gcId _ idx _ => exact resultHasTy_liftCheckedI64 hR
  | hashScalar =>
    rcases hOp with ⟨hA, hR⟩
    have hMix : ∀ h x : Nat,
        (((h &&& u64Max) ^^^ (x &&& u64Max)) * 11400714819323198485 &&& u64Max ^^^
          ((h &&& u64Max) ^^^ (x &&& u64Max)) * 11400714819323198485 &&& u64Max >>> 30) &&& u64Max ≤ u64Max :=
      fun _ _ => Nat.and_le_right
    rcases hA with h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      (rw [h] at hv; cases hv; simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]; exact .uint64 _ Nat.and_le_right)
  | hashString =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | string s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      have hFold : ∀ (l : List UInt8) (init : Nat), init ≤ u64Max ->
          l.foldl (fun acc b => (((acc ^^^ b.toNat) * 1099511628211) &&& u64Max)) init ≤ u64Max := by
        intro l
        induction l with
        | nil => intro init hI; exact hI
        | cons b bs ih => intro init _; exact ih _ Nat.and_le_right
      exact .uint64 _ (hFold s.toUTF8.toList 14695981039346656037 (by decide))
  | hashStrSlice =>
    rcases hOp with ⟨hA, hR⟩; rw [hA] at hv; cases hv with
    | strSlice s =>
      simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hR]
      have hFold : ∀ (l : List UInt8) (init : Nat), init ≤ u64Max ->
          l.foldl (fun acc b => (((acc ^^^ b.toNat) * 1099511628211) &&& u64Max)) init ≤ u64Max := by
        intro l
        induction l with
        | nil => intro init hI; exact hI
        | cons b bs ih => intro init _; exact ih _ Nat.and_le_right
      exact .uint64 _ (hFold s.toUTF8.toList 14695981039346656037 (by decide))
  | debugScalar =>
    cases v <;> (try cases ‹Bool›) <;> (simp only [evalUnary, resultHasTy_ok]; unfold ValHasTy; rw [hOp]; exact .string _)
  | consoleReadLine | fileOpenWrite | fileOpenAppend | fileOpenRead | fileReadAll | fileReadBytes | fileClose
  | fileExists | fileRemove | fileSync | fileSize | fileLock | fileUnlock | dirList | dirCreateAll | dirRemoveAll
  | processArgs | envGet | timeNowMs | timeMonotonicMs | timeMonotonicNs | timeSleepMs
  | chanNew | chanCloneSender | chanCloseSender | chanRecv | chanTryRecv | chanCloseReceiver
  | oneshotNew | oneshotRecv
  | reqChanNew | reqChanCloneSender | reqChanCloseSender | reqChanAccept | reqChanCloseReceiver
  | cancelNew | cancelCloneToken | cancelTrigger | cancelCloseTrigger | cancelIsCancelled | cancelCloseToken
  | crashSnapOpen | crashSnapClose
  | signalInstallInterrupt | signalWasInterrupted | signalClearInterrupt | osRandomBytes =>
    exact False.elim hOp

/-- Static typing for pure Core IR binary operators (all 46 non-IO binary ops). -/
def PureBinOpHasTy (prog : CoreProgram) (op : CoreBinOp) (lhsTy rhsTy resTy : Ty) : Prop :=
  match op with
  | .add | .sub | .mul | .div | .mod | .intQuot | .intRem =>
    stripBorrows lhsTy = .int ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = .int
  | .intCompare =>
    stripBorrows lhsTy = .int ∧ stripBorrows rhsTy = .int ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .floatAdd | .floatSub | .floatMul | .floatDiv =>
    stripBorrows lhsTy = .float ∧ stripBorrows rhsTy = .float ∧ stripBorrows resTy = .float
  | .floatLt | .floatLe | .floatGt | .floatGe | .eqFloat | .neqFloat =>
    stripBorrows lhsTy = .float ∧ stripBorrows rhsTy = .float ∧ stripBorrows resTy = .bool
  | .floatCompare =>
    stripBorrows lhsTy = .float ∧ stripBorrows rhsTy = .float ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .float32Add | .float32Sub | .float32Mul | .float32Div =>
    stripBorrows lhsTy = .float32 ∧ stripBorrows rhsTy = .float32 ∧ stripBorrows resTy = .float32
  | .float32Lt | .float32Le | .float32Gt | .float32Ge | .float32Eq | .float32Neq =>
    stripBorrows lhsTy = .float32 ∧ stripBorrows rhsTy = .float32 ∧ stripBorrows resTy = .bool
  | .float32Compare =>
    stripBorrows lhsTy = .float32 ∧ stripBorrows rhsTy = .float32 ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .floatMathBin false _ =>
    stripBorrows lhsTy = .float ∧ stripBorrows rhsTy = .float ∧ stripBorrows resTy = .float
  | .floatMathBin true _ =>
    stripBorrows lhsTy = .float32 ∧ stripBorrows rhsTy = .float32 ∧ stripBorrows resTy = .float32
  | .fixedAdd w | .fixedSub w | .fixedMul w | .fixedDiv w | .fixedMod w
  | .intWrapAdd w | .intWrapSub w | .intWrapMul w
  | .intBitAnd w | .intBitOr w | .intBitXor w =>
    stripBorrows lhsTy = intWidthTy w ∧ stripBorrows rhsTy = intWidthTy w ∧ stripBorrows resTy = intWidthTy w
  | .intShl w | .intLshr w | .intRotl w | .intRotr w =>
    stripBorrows lhsTy = intWidthTy w ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = intWidthTy w
  | .intAshr w =>
    (w = .i64 ∨ w = .i32) ∧ stripBorrows lhsTy = intWidthTy w ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = intWidthTy w
  | .int32Quot | .int32Rem =>
    stripBorrows lhsTy = .int32 ∧ stripBorrows rhsTy = .int32 ∧ stripBorrows resTy = .int32
  | .fixedEq w | .fixedNeq w | .fixedLt w | .fixedLe w | .fixedGt w | .fixedGe w =>
    stripBorrows lhsTy = intWidthTy w ∧ stripBorrows rhsTy = intWidthTy w ∧ stripBorrows resTy = .bool
  | .fixedCompare w =>
    stripBorrows lhsTy = intWidthTy w ∧ stripBorrows rhsTy = intWidthTy w ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .vecAdd dim | .vecSub dim | .vecMul dim | .vecDiv dim =>
    ∃ vt, vecDimTy dim = some vt ∧ stripBorrows lhsTy = vt ∧ stripBorrows rhsTy = vt ∧ stripBorrows resTy = vt
  | .vecEq dim | .vecNeq dim =>
    ∃ vt, vecDimTy dim = some vt ∧ stripBorrows lhsTy = vt ∧ stripBorrows rhsTy = vt ∧ stripBorrows resTy = .bool
  | .vecScale dim =>
    ∃ vt, vecDimTy dim = some vt ∧ stripBorrows lhsTy = vt ∧ stripBorrows rhsTy = .float32 ∧ stripBorrows resTy = vt
  | .vecDot dim =>
    ∃ vt, vecDimTy dim = some vt ∧ stripBorrows lhsTy = vt ∧ stripBorrows rhsTy = vt ∧ stripBorrows resTy = .float32
  | .vec3Cross =>
    stripBorrows lhsTy = .vec3 ∧ stripBorrows rhsTy = .vec3 ∧ stripBorrows resTy = .vec3
  | .byteAdd | .byteSub =>
    stripBorrows lhsTy = .byte ∧ stripBorrows rhsTy = .byte ∧ stripBorrows resTy = .byte
  | .byteCompare =>
    stripBorrows lhsTy = .byte ∧ stripBorrows rhsTy = .byte ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .charCompare =>
    stripBorrows lhsTy = .char ∧ stripBorrows rhsTy = .char ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .boolCompare =>
    stripBorrows lhsTy = .bool ∧ stripBorrows rhsTy = .bool ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .unitCompare =>
    stripBorrows lhsTy = .unit ∧ stripBorrows rhsTy = .unit ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .eqInt | .neqInt | .lt | .le | .gt | .ge =>
    stripBorrows lhsTy = .int ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = .bool
  | .eqByte | .neqByte =>
    stripBorrows lhsTy = .byte ∧ stripBorrows rhsTy = .byte ∧ stripBorrows resTy = .bool
  | .eqBool | .neqBool =>
    stripBorrows lhsTy = .bool ∧ stripBorrows rhsTy = .bool ∧ stripBorrows resTy = .bool
  | .eqChar | .neqChar =>
    stripBorrows lhsTy = .char ∧ stripBorrows rhsTy = .char ∧ stripBorrows resTy = .bool
  | .eqString | .neqString =>
    stripBorrows lhsTy = .string ∧ stripBorrows rhsTy = .string ∧ stripBorrows resTy = .bool
  | .eqUnit | .neqUnit =>
    stripBorrows lhsTy = .unit ∧ stripBorrows rhsTy = .unit ∧ stripBorrows resTy = .bool
  | .eqArenaId | .neqArenaId =>
    ∃ e1 e2, stripBorrows lhsTy = .arenaId e1 ∧ stripBorrows rhsTy = .arenaId e2 ∧ stripBorrows resTy = .bool
  | .arenaIdCompare =>
    ∃ e1 e2, stripBorrows lhsTy = .arenaId e1 ∧ stripBorrows rhsTy = .arenaId e2 ∧
      stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .eqSlotId | .neqSlotId =>
    ∃ e1 e2, stripBorrows lhsTy = .slotId e1 ∧ stripBorrows rhsTy = .slotId e2 ∧ stripBorrows resTy = .bool
  | .slotIdCompare =>
    ∃ e1 e2, stripBorrows lhsTy = .slotId e1 ∧ stripBorrows rhsTy = .slotId e2 ∧
      stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .eqCompactSlotId | .neqCompactSlotId =>
    ∃ e1 e2, stripBorrows lhsTy = .compactSlotId e1 ∧ stripBorrows rhsTy = .compactSlotId e2 ∧ stripBorrows resTy = .bool
  | .compactSlotIdCompare =>
    ∃ e1 e2, stripBorrows lhsTy = .compactSlotId e1 ∧ stripBorrows rhsTy = .compactSlotId e2 ∧
      stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .eqGcId | .neqGcId =>
    ∃ e1 e2, stripBorrows lhsTy = .gcId e1 ∧ stripBorrows rhsTy = .gcId e2 ∧ stripBorrows resTy = .bool
  | .gcIdCompare =>
    ∃ e1 e2, stripBorrows lhsTy = .gcId e1 ∧ stripBorrows rhsTy = .gcId e2 ∧
      stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .hashCombine =>
    stripBorrows lhsTy = .uint64 ∧ stripBorrows rhsTy = .uint64 ∧ stripBorrows resTy = .uint64
  | .stringAppend =>
    stripBorrows lhsTy = .string ∧ stripBorrows rhsTy = .string ∧ stripBorrows resTy = .string
  | .stringAppendSlice =>
    stripBorrows lhsTy = .string ∧ stripBorrows rhsTy = .strSlice ∧ stripBorrows resTy = .string
  | .stringPushChar =>
    stripBorrows lhsTy = .string ∧ stripBorrows rhsTy = .char ∧ stripBorrows resTy = .string
  | .stringCompare =>
    stripBorrows lhsTy = .string ∧ stripBorrows rhsTy = .string ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .stringByteAt =>
    stripBorrows lhsTy = .string ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = .byte
  | .arrayGet =>
    ∃ e, stripBorrows lhsTy = .array e ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = stripBorrows e
  | .arrayPush =>
    ∃ e, stripBorrows lhsTy = .array e ∧ stripBorrows rhsTy = stripBorrows e ∧ stripBorrows resTy = .array e
  | .arrayAppend =>
    ∃ e1 e2 e3, stripBorrows lhsTy = .array e1 ∧ stripBorrows rhsTy = .array e2 ∧
      stripBorrows resTy = .array e3 ∧ stripBorrows e1 = stripBorrows e3 ∧ stripBorrows e2 = stripBorrows e3
  | .arrayAppendSlice =>
    ∃ e1 e2 e3, stripBorrows lhsTy = .array e1 ∧ stripBorrows rhsTy = .slice e2 ∧
      stripBorrows resTy = .array e3 ∧ stripBorrows e1 = stripBorrows e3 ∧ stripBorrows e2 = stripBorrows e3
  | .arrayReplicate =>
    ∃ e, stripBorrows lhsTy = .int ∧ stripBorrows rhsTy = stripBorrows e ∧ stripBorrows resTy = .array e
  | .sliceGet =>
    ∃ e, stripBorrows lhsTy = .slice e ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = stripBorrows e
  | .strSliceByteAt =>
    stripBorrows lhsTy = .strSlice ∧ stripBorrows rhsTy = .int ∧ stripBorrows resTy = .byte
  | .eqStrSlice | .neqStrSlice =>
    stripBorrows lhsTy = .strSlice ∧ stripBorrows rhsTy = .strSlice ∧ stripBorrows resTy = .bool
  | .strSliceCompare =>
    stripBorrows lhsTy = .strSlice ∧ stripBorrows rhsTy = .strSlice ∧
    stripBorrows resTy = .adt "Ordering" ∧ OrderingValid prog
  | .arenaAlloc =>
    ∃ e, stripBorrows lhsTy = .arena e ∧ stripBorrows rhsTy = stripBorrows e ∧
      stripBorrows resTy = .tuple [.arena e, .arenaId e]
  | .arenaGet =>
    ∃ e1 e2, stripBorrows lhsTy = .arena e1 ∧ stripBorrows rhsTy = .arenaId e2 ∧ stripBorrows resTy = stripBorrows e1
  | .slotMapInsert =>
    ∃ e, stripBorrows lhsTy = .slotMap e ∧ stripBorrows rhsTy = stripBorrows e ∧
      stripBorrows resTy = .tuple [.slotMap e, .slotId e]
  | .compactSlotMapInsert =>
    ∃ e, stripBorrows lhsTy = .compactSlotMap e ∧ stripBorrows rhsTy = stripBorrows e ∧
      stripBorrows resTy = .tuple [.compactSlotMap e, .compactSlotId e]
  | .gcArenaAlloc =>
    ∃ e, stripBorrows lhsTy = .gcArena e ∧ stripBorrows rhsTy = stripBorrows e ∧
      stripBorrows resTy = .tuple [.gcArena e, .gcId e]
  | .gcArenaGet =>
    ∃ e1 e2, stripBorrows lhsTy = .gcArena e1 ∧ stripBorrows rhsTy = .gcId e2 ∧ stripBorrows resTy = stripBorrows e1
  | .consolePrint | .consolePrintRaw | .consoleEprint | .consoleEprintRaw
  | .fileWrite | .fileWriteBytes | .fileRename | .fileReadChunk | .fileChmod | .crashSnapCommit | .processRun
  | .chanSend | .chanRecvTimeout | .oneshotSend | .reqChanCall | .reqChanAcceptTimeout => False

theorem evalBinary_type_sound {prog : CoreProgram} {op : CoreBinOp} {lv rv : Val}
    {lhsTy rhsTy resTy : Ty}
    (hL : ValHasTy prog lv lhsTy) (hR : ValHasTy prog rv rhsTy)
    (hOp : PureBinOpHasTy prog op lhsTy rhsTy resTy) :
    ResultHasTy prog (evalBinary op lv rv) resTy := by
  unfold ValHasTy at hL hR
  cases op with
  | add =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | int a _ => cases hR with | int b _ =>
      exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.1 a b)
  | sub =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | int a _ => cases hR with | int b _ =>
      exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.1 a b)
  | mul =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | int a _ => cases hR with | int b _ =>
      exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.2.1 a b)
  | div =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | int a _ => cases hR with | int b _ =>
      exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.2.2.1 a b)
  | mod =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | int a _ => cases hR with | int b _ =>
      exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.2.2.2 a b)
  | intQuot | intRem =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary]
    split
    · trivial
    · split
      · trivial
      · exact resultHasTy_liftCheckedI64 hRes
  | intCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | int a _ =>
      cases hR with
      | int b _ =>
        have h := valHasTy_ordVal hOrd (if a < b then -1 else if a == b then 0 else 1)
        simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy at h ⊢; rw [hRes]; simpa [stripBorrows] using h
  | floatAdd | floatSub | floatMul | floatDiv =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact resultHasTy_checkFiniteFloat hRes
  | floatLt | floatLe | floatGt | floatGe | eqFloat | neqFloat =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | floatCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | float32Add | float32Sub | float32Mul | float32Div =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR; exact resultHasTy_checkFiniteFloat32 hRes
  | float32Lt | float32Le | float32Gt | float32Ge | float32Eq | float32Neq =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | float32Compare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | floatMathBin isF32 mop =>
    cases isF32
    · rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
      cases hL; cases hR; exact resultHasTy_checkFiniteFloat hRes
    · rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
      cases hL; cases hR; exact resultHasTy_checkFiniteFloat32 hRes
  | fixedAdd w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (simp only [intWidthTy] at hLt hRt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR)
    · exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.1 _ _)
    · exact resultHasTy_liftInt32Result hRes (i32Op_ok_inRange.2.1 _ _)
    · simp only [evalBinary]; split
      · rename_i hLe; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .uint32 _ hLe
      · trivial
    · simp only [evalBinary]; split
      · rename_i hLe; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .uint64 _ hLe
      · trivial
    · simp only [evalBinary]; split
      · rename_i hLe; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .byte _ hLe
      · trivial
  | fixedSub w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (simp only [intWidthTy] at hLt hRt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR)
    · exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.1 _ _)
    · exact resultHasTy_liftInt32Result hRes (i32Op_ok_inRange.2.2.1 _ _)
    · simp only [evalBinary]; split
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .uint32 _ (by omega)
      · trivial
    · simp only [evalBinary]; split
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .uint64 _ (by omega)
      · trivial
    · simp only [evalBinary]; split
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .byte _ (by omega)
      · trivial
  | fixedMul w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (simp only [intWidthTy] at hLt hRt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR)
    · exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.2.1 _ _)
    · exact resultHasTy_liftInt32Result hRes (i32Op_ok_inRange.2.2.2.1 _ _)
    · simp only [evalBinary]; split
      · rename_i hLe; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .uint32 _ hLe
      · trivial
    · simp only [evalBinary]; split
      · rename_i hLe; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .uint64 _ hLe
      · trivial
    · simp only [evalBinary]; split
      · rename_i hLe; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .byte _ hLe
      · trivial
  | fixedDiv w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (simp only [intWidthTy] at hLt hRt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR)
    · exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.2.2.1 _ _)
    · exact resultHasTy_liftInt32Result hRes (i32Op_ok_inRange.2.2.2.2.1 _ _)
    · simp only [evalBinary]; split
      · trivial
      · rename_i ha _ _ _; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .uint32 _ (Nat.le_trans (Nat.div_le_self _ _) ha)
    · simp only [evalBinary]; split
      · trivial
      · rename_i ha _ _ _; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .uint64 _ (Nat.le_trans (Nat.div_le_self _ _) ha)
    · simp only [evalBinary]; split
      · trivial
      · rename_i ha _ _ _; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .byte _ (Nat.le_trans (Nat.div_le_self _ _) ha)
  | fixedMod w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (simp only [intWidthTy] at hLt hRt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR)
    · exact resultHasTy_liftIntResult hRes (i64Op_ok_inRange.2.2.2.2.2 _ _)
    · exact resultHasTy_liftInt32Result hRes (i32Op_ok_inRange.2.2.2.2.2 _ _)
    · simp only [evalBinary]; split
      · trivial
      · rename_i ha _ _ _; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .uint32 _ (Nat.le_trans (Nat.mod_le _ _) ha)
    · simp only [evalBinary]; split
      · trivial
      · rename_i ha _ _ _; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .uint64 _ (Nat.le_trans (Nat.mod_le _ _) ha)
    · simp only [evalBinary]; split
      · trivial
      · rename_i ha _ _ _; simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .byte _ (Nat.le_trans (Nat.mod_le _ _) ha)
  | int32Quot | int32Rem =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR; simp only [evalBinary]; split
    · trivial
    · split
      · trivial
      · exact resultHasTy_liftCheckedI32 hRes
  | fixedEq w | fixedNeq w | fixedLt w | fixedLe w | fixedGt w | fixedGe w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (
      simp only [intWidthTy] at hLt hRt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _)
  | fixedCompare w =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩
    cases w <;> (
      simp only [intWidthTy] at hLt hRt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact valHasTy_ordVal hOrd _)
  | intWrapAdd w | intWrapSub w | intWrapMul w | intBitAnd w | intBitOr w | intBitXor w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (
      simp only [intWidthTy] at hLt hRt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
      first
      | exact .int _ (int64_toInt_inI64Range _)
      | exact .int32 _ (int32_toInt_inI32Range _)
      | exact .uint32 _ (uint32_toNat_le_u32Max _)
      | exact .uint64 _ (uint64_toNat_le_u64Max _)
      | exact .byte _ (uint8_toNat_le_255 _))
  | intShl w | intLshr w =>
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (
      simp only [intWidthTy] at hLt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary]; split
      · trivial
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        first
        | exact .int _ (int64_toInt_inI64Range _)
        | exact .int32 _ (int32_toInt_inI32Range _)
        | exact .uint32 _ (uint32_toNat_le_u32Max _)
        | exact .uint64 _ (uint64_toNat_le_u64Max _)
        | exact .byte _ (uint8_toNat_le_255 _))
  | intAshr w =>
    rcases hOp with ⟨hw, hLt, hRt, hRes⟩
    rcases hw with rfl | rfl <;> (
      simp only [intWidthTy] at hLt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary]; split
      · trivial
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        first
        | exact .int _ (int64_toInt_inI64Range _)
        | exact .int32 _ (int32_toInt_inI32Range _))
  | intRotl w =>
    have hRotlLt : ∀ k u n, bitRotl k u n < 2 ^ k := by
      intro k u n; unfold bitRotl; split
      · exact Nat.mod_lt _ (Nat.two_pow_pos k)
      · exact Nat.mod_lt _ (Nat.two_pow_pos k)
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (
      simp only [intWidthTy] at hLt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary]; split
      · trivial
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        first
        | exact .int _ (int64_toInt_inI64Range _)
        | exact .int32 _ (int32_toInt_inI32Range _)
        | exact .uint32 _ (Nat.le_sub_one_of_lt (hRotlLt 32 _ _))
        | exact .uint64 _ (Nat.le_sub_one_of_lt (hRotlLt 64 _ _))
        | exact .byte _ (Nat.le_sub_one_of_lt (hRotlLt 8 _ _)))
  | intRotr w =>
    have hRotrLt : ∀ k u n, bitRotr k u n < 2 ^ k := by
      intro k u n; unfold bitRotr; split
      · exact Nat.mod_lt _ (Nat.two_pow_pos k)
      · exact Nat.mod_lt _ (Nat.two_pow_pos k)
    rcases hOp with ⟨hLt, hRt, hRes⟩
    cases w <;> (
      simp only [intWidthTy] at hLt hRes; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary]; split
      · trivial
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        first
        | exact .int _ (int64_toInt_inI64Range _)
        | exact .int32 _ (int32_toInt_inI32Range _)
        | exact .uint32 _ (Nat.le_sub_one_of_lt (hRotrLt 32 _ _))
        | exact .uint64 _ (Nat.le_sub_one_of_lt (hRotrLt 64 _ _))
        | exact .byte _ (Nat.le_sub_one_of_lt (hRotrLt 8 _ _)))
  | vecAdd dim | vecSub dim | vecMul dim | vecDiv dim =>
    rcases hOp with ⟨vt, hDim, hLt, hRt, hRes⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteVec2 hRes
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteVec3 hRes
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteVec4 hRes
  | vecEq dim | vecNeq dim =>
    rcases hOp with ⟨vt, hDim, hLt, hRt, hRes⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | vecScale dim =>
    rcases hOp with ⟨vt, hDim, hLt, hRt, hRes⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteVec2 hRes
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteVec3 hRes
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteVec4 hRes
  | vecDot dim =>
    rcases hOp with ⟨vt, hDim, hLt, hRt, hRes⟩
    match dim, hDim with
    | 2, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteFloat32 hRes
    | 3, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteFloat32 hRes
    | 4, hEq =>
      injection hEq with hVt; subst hVt; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
      exact resultHasTy_checkFiniteFloat32 hRes
  | vec3Cross =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR; cases hL; cases hR
    exact resultHasTy_checkFiniteVec3 hRes
  | byteAdd =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | byte a _ => cases hR with | byte b _ =>
      simp only [evalBinary]; split
      · rename_i hLe
        simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .byte (a + b) hLe
      · trivial
  | byteSub =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with | byte a ha => cases hR with | byte b _ =>
      simp only [evalBinary]; split
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        exact .byte (a - b) (by omega)
      · trivial
  | byteCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | charCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | boolCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | unitCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | eqInt | neqInt | lt | le | gt | ge =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | eqByte | neqByte =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | eqBool | neqBool =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | eqChar | neqChar =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | eqString | neqString =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | eqUnit | neqUnit =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | eqArenaId | neqArenaId =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | arenaIdCompare =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | eqSlotId | neqSlotId =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | slotIdCompare =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | eqCompactSlotId | neqCompactSlotId =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | compactSlotIdCompare =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | eqGcId | neqGcId =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | gcIdCompare =>
    rcases hOp with ⟨_, _, hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | hashCombine =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact .uint64 _ Nat.and_le_right
  | stringAppend =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .string _
  | stringAppendSlice =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .string _
  | stringPushChar =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .string _
  | stringCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | stringByteAt =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary]; split
    · trivial
    · split
      · rename_i b _
        simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        have hLt : b.toNat < 256 := UInt8.toNat_lt b
        exact .byte b.toNat (by omega)
      · trivial
  | arrayGet =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | array es _ hElems =>
      cases hR with
      | int idx _ =>
        simp only [evalBinary]; split
        · trivial
        · cases hget : es[idx.toNat]? with
          | none => trivial
          | some v =>
            simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
            exact hElems v (List.mem_of_getElem? hget)
  | arrayPush =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | array es _ hElems =>
      simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
      apply ValHasTyCore.array
      intro v hv
      rcases List.mem_append.mp hv with hm | hm
      · exact hElems v hm
      · simp only [List.mem_singleton] at hm; subst hm; exact hR
  | arrayAppend =>
    rcases hOp with ⟨e1, e2, e3, hLt, hRt, hRes, he1, he2⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | array es1 _ hElems1 =>
      cases hR with
      | array es2 _ hElems2 =>
        simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        apply ValHasTyCore.array
        intro v hv
        rcases List.mem_append.mp hv with hm | hm
        · rw [← he1]; exact hElems1 v hm
        · rw [← he2]; exact hElems2 v hm
  | arrayAppendSlice =>
    rcases hOp with ⟨e1, e2, e3, hLt, hRt, hRes, he1, he2⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | array es1 _ hElems1 =>
      cases hR with
      | slice es2 _ hElems2 =>
        simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        apply ValHasTyCore.array
        intro v hv
        rcases List.mem_append.mp hv with hm | hm
        · rw [← he1]; exact hElems1 v hm
        · rw [← he2]; exact hElems2 v hm
  | arrayReplicate =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | int n _ =>
      simp only [evalBinary]; split
      · trivial
      · simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        apply ValHasTyCore.array
        intro v hv
        rw [List.mem_replicate.mp hv |>.2]; exact hR
  | sliceGet =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | slice es _ hElems =>
      cases hR with
      | int idx _ =>
        simp only [evalBinary]; split
        · trivial
        · cases hget : es[idx.toNat]? with
          | none => trivial
          | some v =>
            simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
            exact hElems v (List.mem_of_getElem? hget)
  | strSliceByteAt =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary]; split
    · trivial
    · split
      · rename_i b _
        simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
        have hLt : b.toNat < 256 := UInt8.toNat_lt b
        exact .byte b.toNat (by omega)
      · trivial
  | eqStrSlice | neqStrSlice =>
    rcases hOp with ⟨hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    exact by simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]; exact .bool _
  | strSliceCompare =>
    rcases hOp with ⟨hLt, hRt, hRes, hOrd⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL; cases hR
    simp only [evalBinary, resultHasTy_ok]; unfold ValHasTy; rw [hRes]
    exact valHasTy_ordVal hOrd _
  | arenaAlloc =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | arena uid es _ hElems =>
      simp only [evalBinary]
      split
      · trivial
      · cases hc : checkedI64 (Int.ofNat es.length) with
        | trap _ => trivial
        | ok id64 =>
          simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
          refine .tuple _ _ (.cons ?_ (.cons (.arenaId uid id64 e) .nil))
          apply ValHasTyCore.arena
          intro v hv
          rcases List.mem_append.mp hv with hm | hm
          · exact hElems v hm
          · simp only [List.mem_singleton] at hm; subst hm; exact hR
  | arenaGet =>
    rcases hOp with ⟨e1, e2, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | arena uid es _ hElems =>
      cases hR with
      | arenaId idUid idx _ =>
        simp only [evalBinary]; split
        · trivial
        · cases hget : es[idx.toNat]? with
          | none => trivial
          | some v =>
            simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
            exact hElems v (List.mem_of_getElem? hget)
  | slotMapInsert =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | slotMap uid slots freeList liveLen _ hSlots hFree hNodup =>
      simp only [evalBinary]
      cases freeList with
      | nil =>
        dsimp only
        split
        · trivial
        · cases hc : checkedI64 (Int.ofNat slots.length) with
          | trap _ => trivial
          | ok idx64 =>
            simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
            refine .tuple _ _ (.cons ?_ (.cons (.slotId uid idx64 0 e) .nil))
            refine .slotMap uid (slots ++ [(0, some rv)]) [] (liveLen + 1) e ?_ (fun _ h => by cases h) List.nodup_nil
            intro p hp v hv
            rcases List.mem_append.mp hp with hm | hm
            · exact hSlots p hm v hv
            · simp only [List.mem_singleton] at hm; subst hm
              injection hv with hveq; subst hveq; exact hR
      | cons reuseIdx restFree =>
        dsimp only
        rcases hFree reuseIdx (List.Mem.head _) with ⟨gen, hGetReuse⟩
        simp only [hGetReuse]
        cases hc : checkedI64 (Int.ofNat reuseIdx) with
        | trap _ => trivial
        | ok idx64 =>
          simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
          have hNdParts := List.nodup_cons.mp hNodup
          refine .tuple _ _ (.cons ?_ (.cons (.slotId uid idx64 gen e) .nil))
          refine .slotMap uid (slots.set reuseIdx (gen, some rv)) restFree (liveLen + 1) e ?_ ?_ hNdParts.2
          · intro p hp v hv
            rcases mem_set_or hp with rfl | hm
            · injection hv with hveq; subst hveq; exact hR
            · exact hSlots p hm v hv
          · intro r hr
            have hNe : reuseIdx ≠ r := fun heq => hNdParts.1 (heq ▸ hr)
            rw [List.getElem?_set_ne hNe]
            exact hFree r (List.Mem.tail _ hr)
  | compactSlotMapInsert =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | compactSlotMap uid slots freeList liveLen _ hSlots hFree hNodup =>
      simp only [evalBinary]
      cases freeList with
      | nil =>
        dsimp only
        split
        · trivial
        · cases hc : checkedI64 (Int.ofNat slots.length) with
          | trap _ => trivial
          | ok idx64 =>
            simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
            refine .tuple _ _ (.cons ?_ (.cons (.compactSlotId uid idx64 0 e) .nil))
            refine .compactSlotMap uid (slots ++ [(0, some rv)]) [] (liveLen + 1) e ?_ (fun _ h => by cases h) List.nodup_nil
            intro p hp v hv
            rcases List.mem_append.mp hp with hm | hm
            · exact hSlots p hm v hv
            · simp only [List.mem_singleton] at hm; subst hm
              injection hv with hveq; subst hveq; exact hR
      | cons reuseIdx restFree =>
        dsimp only
        rcases hFree reuseIdx (List.Mem.head _) with ⟨gen, hGetReuse⟩
        simp only [hGetReuse]
        cases hc : checkedI64 (Int.ofNat reuseIdx) with
        | trap _ => trivial
        | ok idx64 =>
          simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
          have hNdParts := List.nodup_cons.mp hNodup
          refine .tuple _ _ (.cons ?_ (.cons (.compactSlotId uid idx64 gen e) .nil))
          refine .compactSlotMap uid (slots.set reuseIdx (gen, some rv)) restFree (liveLen + 1) e ?_ ?_ hNdParts.2
          · intro p hp v hv
            rcases mem_set_or hp with rfl | hm
            · injection hv with hveq; subst hveq; exact hR
            · exact hSlots p hm v hv
          · intro r hr
            have hNe : reuseIdx ≠ r := fun heq => hNdParts.1 (heq ▸ hr)
            rw [List.getElem?_set_ne hNe]
            exact hFree r (List.Mem.tail _ hr)
  | gcArenaAlloc =>
    rcases hOp with ⟨e, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | gcArena uid es _ hElems =>
      simp only [evalBinary]
      split
      · trivial
      · cases hc : checkedI64 (Int.ofNat es.length) with
        | trap _ => trivial
        | ok id64 =>
          simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
          refine .tuple _ _ (.cons ?_ (.cons (.gcId uid id64 e) .nil))
          apply ValHasTyCore.gcArena
          intro v hv
          rcases List.mem_append.mp hv with hm | hm
          · exact hElems v hm
          · simp only [List.mem_singleton] at hm; subst hm; exact hR
  | gcArenaGet =>
    rcases hOp with ⟨e1, e2, hLt, hRt, hRes⟩; rw [hLt] at hL; rw [hRt] at hR
    cases hL with
    | gcArena uid es _ hElems =>
      cases hR with
      | gcId idUid idx _ =>
        simp only [evalBinary]; split
        · trivial
        · cases hget : es[idx.toNat]? with
          | none => trivial
          | some v =>
            simp only [resultHasTy_ok]; unfold ValHasTy; rw [hRes]
            exact hElems v (List.mem_of_getElem? hget)
  | consolePrint | consolePrintRaw | consoleEprint | consoleEprintRaw
  | fileWrite | fileWriteBytes | fileRename | fileReadChunk | fileChmod | crashSnapCommit | processRun
  | chanSend | chanRecvTimeout | oneshotSend | reqChanCall | reqChanAcceptTimeout => exact False.elim hOp

/-- Tag refinement context tracking proven ADT tags from `ctorTag` + `caseInt` branches. -/
structure TagCtx where
  knownTags : List (String × String × Nat)       -- `(x, mn, tag)` known in `env`
  tagVars : List (String × String × String)      -- `(tagVar, x, mn)` bound by `let tagVar = ctorTag x mn`

/-- Runtime environment `env` honors every refinement in `tctx`. -/
def EnvMatchesTagCtx (prog : CoreProgram) (env : ValEnv) (tctx : TagCtx) : Prop :=
  (∀ x mn tag, (x, mn, tag) ∈ tctx.knownTags ->
    ∃ fs, lookupVal x env = some (.ctor mn tag fs)) ∧
  (∀ tv x mn, (tv, x, mn) ∈ tctx.tagVars ->
    ∀ k : Int, lookupVal tv env = some (.int k) -> 0 ≤ k ->
    (∀ madt, prog.adts.find? (fun a => a.monoName == mn) = some madt ->
      ∀ inner, madt.repr ≠ .unboxedWrapper inner) ->
    ∃ fs, lookupVal x env = some (.ctor mn k.toNat fs))

def TagCtx.empty : TagCtx := { knownTags := [], tagVars := [] }

theorem envMatchesTagCtx_empty (prog : CoreProgram) (env : ValEnv) :
    EnvMatchesTagCtx prog env TagCtx.empty :=
  ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

def TagCtx.killVar (tctx : TagCtx) (name : String) : TagCtx :=
  { knownTags := tctx.knownTags.filter (fun (x, _, _) => x != name)
  , tagVars := tctx.tagVars.filter (fun (tv, x, _) => tv != name && x != name) }

theorem envMatchesTagCtx_cons_kill {prog : CoreProgram} {env : ValEnv} {tctx : TagCtx}
    (h : EnvMatchesTagCtx prog env tctx) (name : String) (v : Val) :
    EnvMatchesTagCtx prog ((name, v) :: env) (tctx.killVar name) := by
  constructor
  · intro x mn tag hx
    rcases List.mem_filter.mp hx with ⟨hxIn, hNe⟩
    have hNe' : (name == x) = false := by
      have : x ≠ name := by intro heq; subst heq; simp at hNe
      exact beq_false_of_ne (Ne.symm this)
    simpa [lookupVal, hNe'] using h.1 x mn tag hxIn
  · intro tv x mn htv k hk hge hNotUnbox
    rcases List.mem_filter.mp htv with ⟨htvIn, hNeBoth⟩
    rcases Bool.and_eq_true_iff.mp hNeBoth with ⟨hTvNe, hXNe⟩
    have hTvNe' : (name == tv) = false := by
      have : tv ≠ name := by intro heq; subst heq; simp at hTvNe
      exact beq_false_of_ne (Ne.symm this)
    have hXNe' : (name == x) = false := by
      have : x ≠ name := by intro heq; subst heq; simp at hXNe
      exact beq_false_of_ne (Ne.symm this)
    simp only [lookupVal, hTvNe', Bool.false_eq_true, ↓reduceIte] at hk
    simpa [lookupVal, hXNe'] using h.2 tv x mn htvIn k hk hge hNotUnbox

/-- Extract newly proven `(x, mn, k.toNat)` tag facts when entering a `caseInt` branch `scrut == k`. -/
def TagCtx.refineBranch (prog : CoreProgram) (tctx : TagCtx) (scrut : Atom) (k : Int) : TagCtx :=
  match scrut with
  | .var tv _ =>
    if 0 ≤ k then
      let added := tctx.tagVars.filterMap fun (tv', x, mn) =>
        if tv' == tv then
          match prog.adts.find? (fun a => a.monoName == mn) with
          | some { repr := .unboxedWrapper _, .. } => none
          | _ => some (x, mn, k.toNat)
        else none
      { tctx with knownTags := added ++ tctx.knownTags }
    else tctx
  | _ => tctx

/-- Static typing for every pure Core IR `CorePrimOp` (excludes Layer 3 `taskScope`/`taskSpawn`). -/
def PurePrimOpHasTy (prog : CoreProgram) (op : CorePrimOp) (argTys : List Ty) (retTy : Ty) : Prop :=
  match op with
  | .vecNew dim =>
    match dim with
    | 2 => ∃ t1 t2, argTys = [t1, t2] ∧
        stripBorrows t1 = .float32 ∧ stripBorrows t2 = .float32 ∧ stripBorrows retTy = .vec2
    | 3 => ∃ t1 t2 t3, argTys = [t1, t2, t3] ∧
        stripBorrows t1 = .float32 ∧ stripBorrows t2 = .float32 ∧ stripBorrows t3 = .float32 ∧
        stripBorrows retTy = .vec3
    | 4 => ∃ t1 t2 t3 t4, argTys = [t1, t2, t3, t4] ∧
        stripBorrows t1 = .float32 ∧ stripBorrows t2 = .float32 ∧
        stripBorrows t3 = .float32 ∧ stripBorrows t4 = .float32 ∧ stripBorrows retTy = .vec4
    | _ => False
  | .arenaTryGet =>
    ∃ e1 e2 t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .arena e1 ∧ stripBorrows t2 = .arenaId e2 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows e1
  | .arenaNext =>
    ∃ e1 e2 t1 mn tId, argTys = [t1, .adt mn] ∧ stripBorrows t1 = .arena e1 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tId] ∧ stripBorrows tId = .arenaId e2
  | .slotMapGet =>
    ∃ e1 e2 t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .slotMap e1 ∧ stripBorrows t2 = .slotId e2 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows e1
  | .slotMapNext =>
    ∃ e1 e2 t1 mn tId, argTys = [t1, .adt mn] ∧ stripBorrows t1 = .slotMap e1 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tId] ∧ stripBorrows tId = .slotId e2
  | .slotMapSet =>
    ∃ e1 e2 t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .slotMap e1 ∧ stripBorrows t2 = .slotId e2 ∧
      stripBorrows t3 = stripBorrows e1 ∧ stripBorrows retTy = .tuple [.slotMap e1, .bool]
  | .slotMapUpdate =>
    ∃ e1 e2 t1 t2 t3 p r, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .slotMap e1 ∧ stripBorrows t2 = .slotId e2 ∧
      stripBorrows t3 = .fn [p] r ∧ stripBorrows p = stripBorrows e1 ∧ stripBorrows r = stripBorrows e1 ∧
      stripBorrows retTy = .tuple [.slotMap e1, .bool]
  | .slotMapRemove =>
    ∃ e1 e2 t1 t2 tSm mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .slotMap e1 ∧ stripBorrows t2 = .slotId e2 ∧
      retTy = .tuple [tSm, .adt mn] ∧ stripBorrows tSm = .slotMap e1 ∧
      AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧ stripBorrows tOut = stripBorrows e1
  | .slotMapDrain =>
    ∃ e t1 t2 t3 p1 p2 r, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .slotMap e ∧ stripBorrows t3 = .fn [p1, p2] r ∧
      stripBorrows p1 = stripBorrows t2 ∧ stripBorrows p2 = stripBorrows e ∧
      stripBorrows r = stripBorrows t2 ∧ stripBorrows retTy = stripBorrows t2
  | .compactSlotMapGet =>
    ∃ e1 e2 t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .compactSlotMap e1 ∧ stripBorrows t2 = .compactSlotId e2 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows e1
  | .compactSlotMapNext =>
    ∃ e1 e2 t1 mn tId, argTys = [t1, .adt mn] ∧ stripBorrows t1 = .compactSlotMap e1 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tId] ∧ stripBorrows tId = .compactSlotId e2
  | .compactSlotMapSet =>
    ∃ e1 e2 t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .compactSlotMap e1 ∧ stripBorrows t2 = .compactSlotId e2 ∧
      stripBorrows t3 = stripBorrows e1 ∧ stripBorrows retTy = .tuple [.compactSlotMap e1, .bool]
  | .compactSlotMapUpdate =>
    ∃ e1 e2 t1 t2 t3 p r, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .compactSlotMap e1 ∧ stripBorrows t2 = .compactSlotId e2 ∧
      stripBorrows t3 = .fn [p] r ∧ stripBorrows p = stripBorrows e1 ∧ stripBorrows r = stripBorrows e1 ∧
      stripBorrows retTy = .tuple [.compactSlotMap e1, .bool]
  | .compactSlotMapRemove =>
    ∃ e1 e2 t1 t2 tSm mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .compactSlotMap e1 ∧ stripBorrows t2 = .compactSlotId e2 ∧
      retTy = .tuple [tSm, .adt mn] ∧ stripBorrows tSm = .compactSlotMap e1 ∧
      AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧ stripBorrows tOut = stripBorrows e1
  | .compactSlotMapDrain =>
    ∃ e t1 t2 t3 p1 p2 r, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .compactSlotMap e ∧ stripBorrows t3 = .fn [p1, p2] r ∧
      stripBorrows p1 = stripBorrows t2 ∧ stripBorrows p2 = stripBorrows e ∧
      stripBorrows r = stripBorrows t2 ∧ stripBorrows retTy = stripBorrows t2
  | .secMapSet =>
    ∃ k v e2 t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .secondaryMap k v ∧ stripBorrows t2 = .slotId e2 ∧
      stripBorrows t3 = stripBorrows v ∧ stripBorrows retTy = .secondaryMap k v
  | .secMapGet =>
    ∃ k v e2 t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .secondaryMap k v ∧ stripBorrows t2 = .slotId e2 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows v
  | .secMapRemove =>
    ∃ k v e2 t1 t2 tSec mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .secondaryMap k v ∧ stripBorrows t2 = .slotId e2 ∧
      retTy = .tuple [tSec, .adt mn] ∧ stripBorrows tSec = .secondaryMap k v ∧
      AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧ stripBorrows tOut = stripBorrows v
  | .compactSecMapSet =>
    ∃ k v e2 t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .secondaryMap k v ∧ stripBorrows t2 = .compactSlotId e2 ∧
      stripBorrows t3 = stripBorrows v ∧ stripBorrows retTy = .secondaryMap k v
  | .compactSecMapGet =>
    ∃ k v e2 t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .secondaryMap k v ∧ stripBorrows t2 = .compactSlotId e2 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows v
  | .compactSecMapRemove =>
    ∃ k v e2 t1 t2 tSec mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .secondaryMap k v ∧ stripBorrows t2 = .compactSlotId e2 ∧
      retTy = .tuple [tSec, .adt mn] ∧ stripBorrows tSec = .secondaryMap k v ∧
      AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧ stripBorrows tOut = stripBorrows v
  | .gcArenaTryGet =>
    ∃ e1 e2 t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .gcArena e1 ∧ stripBorrows t2 = .gcId e2 ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows e1
  | .gcArenaSet =>
    ∃ e1 e2 t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .gcArena e1 ∧ stripBorrows t2 = .gcId e2 ∧
      stripBorrows t3 = stripBorrows e1 ∧ stripBorrows retTy = .gcArena e1
  | .gcArenaCompact =>
    ∃ e rElem ce t1 t2 t3 t4 cp cr rp1 rp2 rr, argTys = [t1, t2, t3, t4] ∧
      stripBorrows t1 = .gcArena e ∧
      stripBorrows t2 = .array rElem ∧ stripBorrows rElem = .gcId e ∧
      stripBorrows t3 = .fn [cp] cr ∧ stripBorrows cp = stripBorrows e ∧
      stripBorrows cr = .array ce ∧ stripBorrows ce = .gcId e ∧
      stripBorrows t4 = .fn [rp1, rp2] rr ∧ stripBorrows rp1 = stripBorrows e ∧
      stripBorrows rp2 = .fn [.gcId e] (.gcId e) ∧ stripBorrows rr = stripBorrows e ∧
      stripBorrows retTy = .tuple [.gcArena e, .array (.gcId e)]
  | .parJoin =>
    ∃ t1 t2 p1 r1 p2 r2, argTys = [t1, t2] ∧
      stripBorrows t1 = .fn [p1] r1 ∧ stripBorrows p1 = .unit ∧
      stripBorrows t2 = .fn [p2] r2 ∧ stripBorrows p2 = .unit ∧
      stripBorrows retTy = .tuple [r1, r2]
  | .parMap =>
    ∃ e t1 t2 p r eOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .array e ∧
      stripBorrows t2 = .fn [p] r ∧ stripBorrows p = stripBorrows e ∧
      stripBorrows retTy = .array eOut ∧ stripBorrows eOut = stripBorrows r
  | .taskScope | .taskScopeWith | .taskSpawn | .chanSelect2 | .chanSelect2Timeout | .consoleReadLineCancel | .processRunCancel | .processRunBytes | .processSpawn | .processWriteStdin | .processCloseStdin | .processReadStdout | .processReadStderr | .processKill | .processWaitCancel | .processClose | .dirCwd | .fileIsDir | .fileStat | .fileSeek | .fileTryLock | .envAll | .trapCatchPure => False
  | .arrayPop =>
    ∃ e t1 tArr mn tOut, argTys = [t1] ∧
      stripBorrows t1 = .array e ∧
      retTy = .tuple [tArr, .adt mn] ∧ stripBorrows tArr = .array e ∧
      AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧ stripBorrows tOut = stripBorrows e
  | .arrayReplace =>
    ∃ e t1 t2 t3 tArr tOut, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .array e ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = stripBorrows e ∧
      stripBorrows retTy = .tuple [tArr, tOut] ∧
      stripBorrows tArr = .array e ∧ stripBorrows tOut = stripBorrows e
  | .arraySlice =>
    ∃ e t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .array e ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      stripBorrows retTy = .slice e
  | .arrayTrySlice =>
    ∃ e t1 t2 t3 mn tOut, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .array e ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = .slice e
  | .sliceTryGet =>
    ∃ e t1 t2 mn tOut, argTys = [t1, t2] ∧
      stripBorrows t1 = .slice e ∧ stripBorrows t2 = .int ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = stripBorrows e
  | .sliceSub =>
    ∃ e t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .slice e ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      stripBorrows retTy = .slice e
  | .sliceTrySub =>
    ∃ e t1 t2 t3 mn tOut, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .slice e ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = .slice e
  | .stringSlice =>
    ∃ t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .string ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      stripBorrows retTy = .strSlice
  | .stringTrySlice =>
    ∃ t1 t2 t3 mn tOut, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .string ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = .strSlice
  | .strSliceSub =>
    ∃ t1 t2 t3, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .strSlice ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      stripBorrows retTy = .strSlice
  | .strSliceTrySub =>
    ∃ t1 t2 t3 mn tOut, argTys = [t1, t2, t3] ∧
      stripBorrows t1 = .strSlice ∧ stripBorrows t2 = .int ∧ stripBorrows t3 = .int ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [tOut] ∧
      stripBorrows tOut = .strSlice
  | .strSliceCharAt =>
    ∃ t1 t2 mn, argTys = [t1, t2] ∧
      stripBorrows t1 = .strSlice ∧ stripBorrows t2 = .int ∧
      retTy = .adt mn ∧ AdtHasCtor prog mn 0 [] ∧ AdtHasCtor prog mn 1 [.char]

/-! Exhaustive static typing judgment for pure Core IR expressions (excludes Layer 3 IO & Layer 4 FFI). -/
inductive PureExprHasTy (prog : CoreProgram) : TyEnv -> TagCtx -> CoreExpr -> Ty -> Prop where
  | atom {Γ tctx a ty} :
      AtomHasTy Γ a ty ->
      PureExprHasTy prog Γ tctx (.atom a) ty
  | stringLit {Γ tctx s} :
      PureExprHasTy prog Γ tctx (.stringLit s) .string
  | unary {Γ tctx op arg argTy resTy} :
      AtomHasTy Γ arg argTy ->
      PureUnOpHasTy prog op argTy resTy ->
      PureExprHasTy prog Γ tctx (.unary op arg resTy) resTy
  | binary {Γ tctx op lhs rhs lhsTy rhsTy resTy} :
      AtomHasTy Γ lhs lhsTy ->
      AtomHasTy Γ rhs rhsTy ->
      PureBinOpHasTy prog op lhsTy rhsTy resTy ->
      PureExprHasTy prog Γ tctx (.binary op lhs rhs resTy) resTy
  | primCall {Γ tctx op args argTys retTy} :
      ListAtomHasTy Γ args argTys ->
      PurePrimOpHasTy prog op argTys retTy ->
      PureExprHasTy prog Γ tctx (.primCall op args retTy) retTy
  | callDirect {Γ tctx fnName fn args retTy} :
      lookupFn fnName prog.functions = some fn ->
      ListAtomHasTy Γ args (fn.params.map Prod.snd) ->
      stripBorrows fn.retTy = stripBorrows retTy ->
      PureExprHasTy prog Γ tctx (.callDirect fnName args retTy) retTy
  | makeClosure {Γ tctx cloName clo caps fnTy} :
      lookupClo cloName prog.closures = some clo ->
      ListAtomHasTy Γ caps (clo.captures.map Prod.snd) ->
      stripBorrows fnTy = .fn (clo.params.map Prod.snd) clo.retTy ->
      PureExprHasTy prog Γ tctx (.makeClosure cloName caps fnTy) fnTy
  | callClosure {Γ tctx callee args paramTys retTy outTy} :
      AtomHasTy Γ callee (.fn paramTys retTy) ->
      ListAtomHasTy Γ args paramTys ->
      stripBorrows retTy = stripBorrows outTy ->
      PureExprHasTy prog Γ tctx (.callClosure callee args outTy) outTy
  | makeTuple {Γ tctx elems ts ty} :
      ListAtomHasTy Γ elems ts ->
      stripBorrows ty = .tuple ts ->
      PureExprHasTy prog Γ tctx (.makeTuple elems ty) ty
  | tupleProj {Γ tctx target ts idx ty tElem} :
      AtomHasTy Γ target (.tuple ts) ->
      ts[idx]? = some tElem ->
      stripBorrows tElem = stripBorrows ty ->
      PureExprHasTy prog Γ tctx (.tupleProj target idx ty) ty
  | makeRecord {Γ tctx mn mrec fields ty} :
      prog.records.find? (fun r => r.monoName == mn) = some mrec ->
      ListAtomHasTy Γ fields (mrec.fields.map Prod.snd) ->
      stripBorrows ty = .record mn ->
      PureExprHasTy prog Γ tctx (.makeRecord mn fields ty) ty
  | recordProj {Γ tctx target mn mrec idx ty fname fty} :
      AtomHasTy Γ target (.record mn) ->
      prog.records.find? (fun r => r.monoName == mn) = some mrec ->
      mrec.fields[idx]? = some (fname, fty) ->
      stripBorrows fty = stripBorrows ty ->
      PureExprHasTy prog Γ tctx (.recordProj target mn idx ty) ty
  | recordSetInPlace {Γ tctx target mn mrec idx val fname fty ty} :
      AtomHasTy Γ target (.record mn) ->
      prog.records.find? (fun r => r.monoName == mn) = some mrec ->
      mrec.fields[idx]? = some (fname, fty) ->
      AtomHasTy Γ val fty ->
      stripBorrows ty = .record mn ->
      PureExprHasTy prog Γ tctx (.recordSetInPlace target mn idx val ty) ty
  | makeCtorRegistered {Γ tctx mn madt c tag fields ty} :
      prog.adts.find? (fun a => a.monoName == mn) = some madt ->
      (∀ inner, madt.repr ≠ .unboxedWrapper inner) ->
      c ∈ madt.ctors ->
      c.tag = tag ->
      ListAtomHasTy Γ fields c.fields ->
      stripBorrows ty = .adt mn ->
      PureExprHasTy prog Γ tctx (.makeCtor mn tag fields ty) ty
  | makeCtorUnboxed {Γ tctx mn madt c inner tag a ty} :
      prog.adts.find? (fun a => a.monoName == mn) = some madt ->
      madt.repr = .unboxedWrapper inner ->
      c ∈ madt.ctors ->
      c.tag = tag ->
      AtomHasTy Γ a inner ->
      stripBorrows ty = .adt mn ->
      PureExprHasTy prog Γ tctx (.makeCtor mn tag [a] ty) ty
  | ctorTag {Γ tctx target mn} :
      AtomHasTy Γ target (.adt mn) ->
      PureExprHasTy prog Γ tctx (.ctorTag target mn) .int
  | ctorProjUnboxed {Γ tctx target mn madt inner tag ty} :
      AtomHasTy Γ target (.adt mn) ->
      prog.adts.find? (fun a => a.monoName == mn) = some madt ->
      madt.repr = .unboxedWrapper inner ->
      stripBorrows inner = stripBorrows ty ->
      PureExprHasTy prog Γ tctx (.ctorProj target mn tag 0 ty) ty
  | ctorProjBoxed {Γ tctx x xTy mn madt tag idx ty} :
      AtomHasTy Γ (.var x xTy) (.adt mn) ->
      ((x, mn, tag) ∈ tctx.knownTags ∨ (madt.ctors.length = 1 ∧ ∃ c ∈ madt.ctors, c.tag = tag)) ->
      prog.adts.find? (fun a => a.monoName == mn) = some madt ->
      (∀ inner, madt.repr ≠ .unboxedWrapper inner) ->
      (∀ c ∈ madt.ctors, c.tag = tag -> ∃ fty, c.fields[idx]? = some fty ∧ stripBorrows fty = stripBorrows ty) ->
      PureExprHasTy prog Γ tctx (.ctorProj (.var x xTy) mn tag idx ty) ty
  | makeArray {Γ tctx elems elemTy} :
      (∀ a ∈ elems, AtomHasTy Γ a elemTy) ->
      PureExprHasTy prog Γ tctx (.makeArray elems elemTy) (.array elemTy)
  | arraySet {Γ tctx arr idx val elemTy} :
      AtomHasTy Γ arr (.array elemTy) ->
      AtomHasTy Γ idx .int ->
      AtomHasTy Γ val elemTy ->
      PureExprHasTy prog Γ tctx (.arraySet arr idx val elemTy) (.array elemTy)
  | arraySwap {Γ tctx arr i j elemTy} :
      AtomHasTy Γ arr (.array elemTy) ->
      AtomHasTy Γ i .int ->
      AtomHasTy Γ j .int ->
      PureExprHasTy prog Γ tctx (.arraySwap arr i j elemTy) (.array elemTy)
  | borrowVal {Γ tctx target ty} :
      AtomHasTy Γ target ty ->
      PureExprHasTy prog Γ tctx (.borrowVal target ty) ty
  | takeOwned {Γ tctx target ty} :
      AtomHasTy Γ target ty ->
      PureExprHasTy prog Γ tctx (.takeOwned target ty) ty
  | cloneVal {Γ tctx target ty} :
      AtomHasTy Γ target ty ->
      PureExprHasTy prog Γ tctx (.cloneVal target ty) ty
  | dropVal {Γ tctx target targTy t} :
      AtomHasTy Γ target targTy ->
      PureExprHasTy prog Γ tctx (.dropVal target t) .unit
  | freeShallow {Γ tctx target targTy} :
      AtomHasTy Γ target targTy ->
      PureExprHasTy prog Γ tctx (.freeShallow target) .unit
  | letVal {Γ tctx name ty rhs body resTy} :
      PureExprHasTy prog Γ tctx rhs ty ->
      PureExprHasTy prog ((name, ty) :: Γ) (tctx.killVar name) body resTy ->
      PureExprHasTy prog Γ tctx (.letVal name ty rhs body) resTy
  | letCtorTag {Γ tctx name x xTy mn body resTy} :
      AtomHasTy Γ (.var x xTy) (.adt mn) ->
      name ≠ x ->
      PureExprHasTy prog ((name, .int) :: Γ)
        { (tctx.killVar name) with tagVars := (name, x, mn) :: (tctx.killVar name).tagVars }
        body resTy ->
      PureExprHasTy prog Γ tctx (.letVal name .int (.ctorTag (.var x xTy) mn) body) resTy
  | caseBool {Γ tctx scrut onT onF resTy} :
      AtomHasTy Γ scrut .bool ->
      PureExprHasTy prog Γ tctx onT resTy ->
      PureExprHasTy prog Γ tctx onF resTy ->
      PureExprHasTy prog Γ tctx (.caseBool scrut onT onF resTy) resTy
  | caseInt {Γ tctx scrut branches defBr resTy} :
      AtomHasTy Γ scrut .int ->
      (∀ k br, (k, br) ∈ branches ->
        PureExprHasTy prog Γ (tctx.refineBranch prog scrut k) br resTy) ->
      PureExprHasTy prog Γ tctx defBr resTy ->
      PureExprHasTy prog Γ tctx (.caseInt scrut branches defBr resTy) resTy
  | trap {Γ tctx reason ty} :
      PureExprHasTy prog Γ tctx (.trap reason ty) ty

/-- A pure `CoreProgram` is well-typed when every top-level function and closure body
    is well-typed under its parameter (and capture) types. -/
def PureProgWellTyped (prog : CoreProgram) : Prop :=
  (∀ fn ∈ prog.functions, PureExprHasTy prog fn.params TagCtx.empty fn.body fn.retTy) ∧
  (∀ clo ∈ prog.closures, PureExprHasTy prog (clo.params ++ clo.captures) TagCtx.empty clo.body clo.retTy)

theorem lookupFn_mem {name : String} {fns : List CoreFn} {fn : CoreFn}
    (h : lookupFn name fns = some fn) : fn ∈ fns := by
  induction fns with
  | nil => simp [lookupFn] at h
  | cons f rest ih =>
    unfold lookupFn at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

theorem lookupClo_mem {name : String} {clos : List CoreClosureFn} {clo : CoreClosureFn}
    (h : lookupClo name clos = some clo) : clo ∈ clos := by
  induction clos with
  | nil => simp [lookupClo] at h
  | cons c rest ih =>
    unfold lookupClo at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

theorem findIntBranch_mem {n : Int} {brs : List (Int × CoreExpr)} {e : CoreExpr}
    (h : findIntBranch n brs = some e) : (n, e) ∈ brs := by
  induction brs with
  | nil => simp [findIntBranch] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, br⟩
    unfold findIntBranch at h
    split at h
    · rename_i heq
      have hkeq : k = n := beq_iff_eq.mp heq
      simp only [Option.some.injEq] at h
      subst hkeq; subst h
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

theorem evalAtoms_array_sound {prog : CoreProgram} {env : ValEnv} {Γ : TyEnv}
    {elems : List Atom} {elemTy : Ty}
    (hEnv : EnvHasTy prog env Γ) (hElems : ∀ a ∈ elems, AtomHasTy Γ a elemTy) :
    ∃ vs, evalAtoms env elems [] = .ok vs ∧ ∀ v ∈ vs, ValHasTy prog v elemTy := by
  have hGen : ∀ acc, (∀ v ∈ acc, ValHasTy prog v elemTy) ->
      ∃ vs, evalAtoms env elems acc = .ok vs ∧ ∀ v ∈ vs, ValHasTy prog v elemTy := by
    induction elems with
    | nil =>
      intro acc hAcc
      refine ⟨acc.reverse, rfl, fun v hv => hAcc v (List.mem_reverse.mp hv)⟩
    | cons a rest ih =>
      intro acc hAcc
      rcases evalAtom_type_sound hEnv (hElems a (List.Mem.head _)) with ⟨v, hvEval, hvTy⟩
      have hAcc' : ∀ u ∈ v :: acc, ValHasTy prog u elemTy := by
        intro u hu
        cases hu with
        | head => exact hvTy
        | tail _ ht => exact hAcc u ht
      rcases ih (fun x hx => hElems x (List.Mem.tail _ hx)) (v :: acc) hAcc' with ⟨vs, hEv, hVs⟩
      exact ⟨vs, by unfold evalAtoms; rw [hvEval]; exact hEv, hVs⟩
  exact hGen [] (fun _ h => by cases h)

private theorem map_fst_zip_eq (ks : List String) (vs : List Val)
    (hLen : ks.length = vs.length) :
    (ks.zip vs).map Prod.fst = ks := by
  induction ks generalizing vs with
  | nil => simp
  | cons k rk ih =>
    cases vs with
    | nil => simp at hLen
    | cons v rv =>
      simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact ih rv (by simpa using hLen)

/-- Successful steps preserve the value type regardless of the final supply. -/
def StepHasTy (prog : CoreProgram) (r : StepResult) (ty : Ty) : Prop :=
  ResultHasTy prog r.result ty

@[simp] theorem stepHasTy_ok (prog : CoreProgram) (ids : ContainerIds) (v : Val) (ty : Ty) :
    StepHasTy prog (.ok ids v) ty = ValHasTy prog v ty := rfl
@[simp] theorem stepHasTy_trap (prog : CoreProgram) (r : TrapReason) (ty : Ty) :
    StepHasTy prog (.trap r) ty = True := rfl
@[simp] theorem stepHasTy_oos (prog : CoreProgram) (ty : Ty) :
    StepHasTy prog .outOfSteps ty = True := rfl
@[simp] theorem stepHasTy_err (prog : CoreProgram) (m : String) (ty : Ty) :
    StepHasTy prog (.internalError m) ty = False := rfl
@[simp] theorem stepHasTy_withIds {prog : CoreProgram} {r : EvalResult} {ty : Ty} {ids : ContainerIds} :
    StepHasTy prog (r.withIds ids) ty = ResultHasTy prog r ty := by cases r <;> rfl

@[simp] theorem withIds_result (ids : ContainerIds) (r : EvalResult) :
    (r.withIds ids).result = r := by cases r <;> rfl

private theorem withIds_ok {ids next : ContainerIds} {r : EvalResult} {v : Val}
    (h : r.withIds ids = .ok next v) : r = .ok v := by
  have h' := congrArg StepResult.result h
  rw [withIds_result] at h'
  exact h'

theorem evalCloStep_type_sound {prog : CoreProgram} {step : EvalStep} (ids : ContainerIds)
    (hProg : PureProgWellTyped prog)
    (hStep : ∀ s Γ env e ty, EnvHasTy prog env Γ -> PureExprHasTy prog Γ TagCtx.empty e ty ->
      StepHasTy prog (step s env e) ty)
    {fnVal : Val} {cArgs : List Val} {paramTys : List Ty} {retTy : Ty}
    (hFn : ValHasTyCore prog fnVal (.fn paramTys retTy))
    (hArgs : ListValHasTy prog cArgs paramTys) :
    StepHasTy prog (evalCloStep prog step ids fnVal cArgs) retTy := by
  cases hFn with
  | closure cloName clo capVals hCloLook hCapTys =>
    have hCapLen : capVals.length = clo.captures.length := by
      have := listValHasTy_length hCapTys; simpa using this
    have hArgLen : cArgs.length = clo.params.length := by
      have := listValHasTy_length hArgs; simpa using this
    simp only [evalCloStep, hCloLook, hCapLen, hArgLen, bne_self_eq_false, Bool.false_eq_true,
      Bool.or_self, ↓reduceIte]
    have hCallEnv : EnvHasTy prog
        (((clo.params.map Prod.fst).zip cArgs) ++ ((clo.captures.map Prod.fst).zip capVals))
        (clo.params ++ clo.captures) :=
      envHasTy_append (envHasTy_zip_params hArgs) (envHasTy_zip_params hCapTys)
        (map_fst_zip_eq _ _ (by simp [hArgLen]))
    exact hStep ids (clo.params ++ clo.captures) _ clo.body clo.retTy hCallEnv (hProg.2 clo (lookupClo_mem hCloLook))
  | gcRemapFn oldUid newUid fwd elem =>
    cases hArgs with
    | cons hArg0 hNil =>
      cases hNil
      simp only [stripBorrows] at hArg0
      cases hArg0 with
      | gcId idUid idx _ =>
        simp only [evalCloStep]
        split
        · trivial
        · cases fwd.find? (fun x => x.1 == idx.toNat) with
          | none => trivial
          | some pair =>
            simp only [stepHasTy_ok]
            unfold ValHasTy; simp only [stripBorrows]
            exact .gcId newUid (Int.ofNat pair.2) elem

theorem evalSlotMapDrainLoop_type_sound {prog : CoreProgram} {step : EvalStep} (ids : ContainerIds)
    (hProg : PureProgWellTyped prog)
    (hStep : ∀ s Γ env e ty, EnvHasTy prog env Γ -> PureExprHasTy prog Γ TagCtx.empty e ty ->
      StepHasTy prog (step s env e) ty)
    {fnVal : Val} {p1 p2 r accTy elemTy : Ty}
    (hFn : ValHasTyCore prog fnVal (.fn [p1, p2] r))
    (hp1 : stripBorrows p1 = stripBorrows accTy)
    (hp2 : stripBorrows p2 = stripBorrows elemTy)
    (hr : stripBorrows r = stripBorrows accTy)
    (slots : List (Int × Option Val))
    (hSlots : ∀ p ∈ slots, ∀ v, p.2 = some v -> ValHasTyCore prog v (stripBorrows elemTy))
    (acc : Val) (hAcc : ValHasTyCore prog acc (stripBorrows accTy)) :
    StepHasTy prog (evalSlotMapDrainLoop prog step ids fnVal slots acc) accTy := by
  induction slots generalizing ids acc with
  | nil => exact hAcc
  | cons hd rest ih =>
    rcases hd with ⟨g, ov⟩
    cases ov with
    | none =>
      exact ih ids (fun p hp => hSlots p (List.Mem.tail _ hp)) acc hAcc
    | some v =>
      have hvTy : ValHasTyCore prog v (stripBorrows elemTy) :=
        hSlots (g, some v) (List.Mem.head _) v rfl
      have hCall := evalCloStep_type_sound ids hProg hStep hFn
        (.cons (hp1.symm ▸ hAcc) (.cons (hp2.symm ▸ hvTy) .nil))
      simp only [evalSlotMapDrainLoop]
      cases hEv : evalCloStep prog step ids fnVal [acc, v] with
      | ok next acc' =>
        simp only [hEv, stepHasTy_ok] at hCall
        unfold ValHasTy at hCall; rw [hr] at hCall
        exact ih next (fun p hp => hSlots p (List.Mem.tail _ hp)) acc' hCall
      | trap _ | outOfSteps => trivial
      | internalError _ => simp [hEv] at hCall

theorem evalParMapLoop_type_sound {prog : CoreProgram} {step : EvalStep} (ids : ContainerIds)
    (hProg : PureProgWellTyped prog)
    (hStep : ∀ s Γ env e ty, EnvHasTy prog env Γ -> PureExprHasTy prog Γ TagCtx.empty e ty ->
      StepHasTy prog (step s env e) ty)
    {fnVal : Val} {p r elemTy outElem : Ty}
    (hFn : ValHasTyCore prog fnVal (.fn [p] r))
    (hp : stripBorrows p = stripBorrows elemTy)
    (hr : stripBorrows outElem = stripBorrows r)
    (xs : List Val) (hXs : ∀ v ∈ xs, ValHasTyCore prog v (stripBorrows elemTy))
    (acc : List Val) (hAcc : ∀ v ∈ acc, ValHasTyCore prog v (stripBorrows outElem)) :
    StepHasTy prog (evalParMapLoop prog step ids fnVal xs acc) (.array outElem) := by
  induction xs generalizing ids acc with
  | nil =>
    simp only [evalParMapLoop, stepHasTy_ok]
    unfold ValHasTy; simp only [stripBorrows]
    exact .array acc.reverse outElem (fun v hv => hAcc v (List.mem_reverse.mp hv))
  | cons x rest ih =>
    have hxTy : ValHasTyCore prog x (stripBorrows elemTy) := hXs x (List.Mem.head _)
    have hCall := evalCloStep_type_sound ids hProg hStep hFn (.cons (hp.symm ▸ hxTy) .nil)
    simp only [evalParMapLoop]
    cases hEv : evalCloStep prog step ids fnVal [x] with
    | ok next y =>
      simp only [hEv, stepHasTy_ok] at hCall
      unfold ValHasTy at hCall; rw [← hr] at hCall
      exact ih next (fun v hv => hXs v (List.Mem.tail _ hv)) (y :: acc) (by
        intro v hv; cases hv with
        | head => exact hCall
        | tail _ ht => exact hAcc v ht)
    | trap _ | outOfSteps => trivial
    | internalError _ => simp [hEv] at hCall

private theorem listValHasTy_inv1 {prog : CoreProgram} {vs : List Val} {t1 : Ty}
    (h : ListValHasTy prog vs [t1]) :
    ∃ v1, vs = [v1] ∧ ValHasTyCore prog v1 (stripBorrows t1) := by
  cases h with
  | cons hv1 hNil => cases hNil; exact ⟨_, rfl, hv1⟩

private theorem listValHasTy_inv2 {prog : CoreProgram} {vs : List Val} {t1 t2 : Ty}
    (h : ListValHasTy prog vs [t1, t2]) :
    ∃ v1 v2, vs = [v1, v2] ∧
      ValHasTyCore prog v1 (stripBorrows t1) ∧ ValHasTyCore prog v2 (stripBorrows t2) := by
  cases h with
  | cons hv1 hR1 =>
    cases hR1 with
    | cons hv2 hNil => cases hNil; exact ⟨_, _, rfl, hv1, hv2⟩

private theorem listValHasTy_inv3 {prog : CoreProgram} {vs : List Val} {t1 t2 t3 : Ty}
    (h : ListValHasTy prog vs [t1, t2, t3]) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      ValHasTyCore prog v1 (stripBorrows t1) ∧ ValHasTyCore prog v2 (stripBorrows t2) ∧
      ValHasTyCore prog v3 (stripBorrows t3) := by
  cases h with
  | cons hv1 hR1 =>
    cases hR1 with
    | cons hv2 hR2 =>
      cases hR2 with
      | cons hv3 hNil => cases hNil; exact ⟨_, _, _, rfl, hv1, hv2, hv3⟩

private theorem listValHasTy_inv4 {prog : CoreProgram} {vs : List Val} {t1 t2 t3 t4 : Ty}
    (h : ListValHasTy prog vs [t1, t2, t3, t4]) :
    ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧
      ValHasTyCore prog v1 (stripBorrows t1) ∧ ValHasTyCore prog v2 (stripBorrows t2) ∧
      ValHasTyCore prog v3 (stripBorrows t3) ∧ ValHasTyCore prog v4 (stripBorrows t4) := by
  cases h with
  | cons hv1 hR1 =>
    cases hR1 with
    | cons hv2 hR2 =>
      cases hR2 with
      | cons hv3 hR3 =>
        cases hR3 with
        | cons hv4 hNil => cases hNil; exact ⟨_, _, _, _, rfl, hv1, hv2, hv3, hv4⟩

private theorem evalGcAddNode_list_sound {prog : CoreProgram} {oldUid : Int} {oldLen : Nat} {e : Ty}
    (vs : List Val) (hVs : ∀ v ∈ vs, ValHasTyCore prog v (.gcId e))
    (st : List (Nat × Nat) × List Nat × List Nat) :
    match vs.foldlM (fun (f, o, q) r => evalGcAddNode oldUid oldLen f o q r) st with
    | .ok _ => True
    | .error res => StepHasTy prog res (.tuple [.gcArena e, .array (.gcId e)]) := by
  induction vs generalizing st with
  | nil => simp [pure, Except.pure]
  | cons v rest ih =>
    rcases st with ⟨f, o, q⟩
    have hv := hVs v (List.Mem.head _)
    cases hv with
    | gcId rUid rIdx _ =>
      simp only [List.foldlM_cons, evalGcAddNode]
      by_cases hBad : (rUid != oldUid || decide (rIdx < 0) || decide (rIdx ≥ Int.ofNat oldLen)) = true
      · simp only [hBad, ↓reduceIte, bind, Except.bind, stepHasTy_trap]
      · simp only [hBad, Bool.false_eq_true, ↓reduceIte]
        by_cases hSeen : f.any (fun x => x.1 == rIdx.toNat) = true
        · simp only [hSeen, ↓reduceIte, bind, Except.bind]
          exact ih (fun x hx => hVs x (List.Mem.tail _ hx)) (f, o, q)
        · simp only [hSeen, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
          exact ih (fun x hx => hVs x (List.Mem.tail _ hx))
            (f ++ [(rIdx.toNat, o.length)], o ++ [rIdx.toNat], q ++ [rIdx.toNat])

private theorem evalGcBfs_sound {prog : CoreProgram} {step : EvalStep} (ids : ContainerIds)
    (hProg : PureProgWellTyped prog)
    (hStep : ∀ s Γ env e ty, EnvHasTy prog env Γ -> PureExprHasTy prog Γ TagCtx.empty e ty ->
      StepHasTy prog (step s env e) ty)
    {oldUid : Int} {elems : List Val} {chFn : Val} {e cp cr ce : Ty}
    (hElems : ∀ v ∈ elems, ValHasTyCore prog v (stripBorrows e))
    (hCh : ValHasTyCore prog chFn (.fn [cp] cr))
    (hcp : stripBorrows cp = stripBorrows e)
    (hcr : stripBorrows cr = .array ce)
    (hce : stripBorrows ce = .gcId e)
    (fuel : Nat) (fwd : List (Nat × Nat)) (ord queue : List Nat) :
    match evalGcBfs prog step ids oldUid elems chFn fuel fwd ord queue with
    | .ok _ => True
    | .error res => StepHasTy prog res (.tuple [.gcArena e, .array (.gcId e)]) := by
  induction fuel generalizing ids fwd ord queue with
  | zero => simp [evalGcBfs]
  | succ f' ih =>
    cases queue with
    | nil => simp [evalGcBfs]
    | cons cur rest =>
      simp only [evalGcBfs]
      cases hGet : elems[cur]? with
      | none => simp
      | some curVal =>
        dsimp only
        have hCurMem : curVal ∈ elems := List.mem_of_getElem? hGet
        have hCurTy : ValHasTyCore prog curVal (stripBorrows e) := hElems curVal hCurMem
        have hCall := evalCloStep_type_sound ids hProg hStep hCh (.cons (hcp.symm ▸ hCurTy) .nil)
        cases hEv : evalCloStep prog step ids chFn [curVal] with
        | ok next resVal =>
          simp only [hEv, stepHasTy_ok] at hCall
          unfold ValHasTy at hCall; rw [hcr] at hCall
          cases hCall with
          | array childVals _ hChilds =>
            dsimp only
            have hChilds' : ∀ v ∈ childVals, ValHasTyCore prog v (.gcId e) := by
              intro v hv; have := hChilds v hv; rwa [hce] at this
            have hAdd := evalGcAddNode_list_sound (oldUid := oldUid) (oldLen := elems.length)
              childVals hChilds' (fwd, ord, rest)
            cases hFold : childVals.foldlM (fun (f, o, qAcc) c => evalGcAddNode oldUid elems.length f o qAcc c) (fwd, ord, rest) with
            | error errRes => simp only [hFold] at hAdd ⊢; exact hAdd
            | ok triple =>
              rcases triple with ⟨fwd1, ord1, q1⟩
              exact ih next fwd1 ord1 q1
        | trap _ | outOfSteps => simp
        | internalError _ => simp [hEv] at hCall

private theorem evalGcBuildNew_sound {prog : CoreProgram} {step : EvalStep} (ids : ContainerIds)
    (hProg : PureProgWellTyped prog)
    (hStep : ∀ s Γ env e ty, EnvHasTy prog env Γ -> PureExprHasTy prog Γ TagCtx.empty e ty ->
      StepHasTy prog (step s env e) ty)
    {elems : List Val} {rmFn remapIdClo : Val} {e rp1 rp2 rr : Ty}
    (hElems : ∀ v ∈ elems, ValHasTyCore prog v (stripBorrows e))
    (hRm : ValHasTyCore prog rmFn (.fn [rp1, rp2] rr))
    (hrp1 : stripBorrows rp1 = stripBorrows e)
    (hrp2 : stripBorrows rp2 = .fn [.gcId e] (.gcId e))
    (hrr : stripBorrows rr = stripBorrows e)
    (hRemap : ValHasTyCore prog remapIdClo (.fn [.gcId e] (.gcId e)))
    (ord : List Nat) (acc : List Val) (hAcc : ∀ v ∈ acc, ValHasTyCore prog v (stripBorrows e)) :
    match evalGcBuildNew prog step ids elems rmFn remapIdClo ord acc with
    | .ok (_, newElems) => ∀ v ∈ newElems, ValHasTyCore prog v (stripBorrows e)
    | .error res => StepHasTy prog res (.tuple [.gcArena e, .array (.gcId e)]) := by
  induction ord generalizing ids acc with
  | nil =>
    simp only [evalGcBuildNew]
    intro v hv; exact hAcc v (List.mem_reverse.mp hv)
  | cons oldIdx rest ih =>
    simp only [evalGcBuildNew]
    cases hGet : elems[oldIdx]? with
    | none => simp
    | some oldVal =>
      dsimp only
      have hOldTy : ValHasTyCore prog oldVal (stripBorrows e) := hElems oldVal (List.mem_of_getElem? hGet)
      have hCall := evalCloStep_type_sound ids hProg hStep hRm
        (.cons (hrp1.symm ▸ hOldTy) (.cons (hrp2.symm ▸ hRemap) .nil))
      cases hEv : evalCloStep prog step ids rmFn [oldVal, remapIdClo] with
      | ok next nv =>
        simp only [hEv, stepHasTy_ok] at hCall
        unfold ValHasTy at hCall; rw [hrr] at hCall
        exact ih next (nv :: acc) (by
          intro v hv; cases hv with
          | head => exact hCall
          | tail _ ht => exact hAcc v ht)
      | trap _ | outOfSteps => simp
      | internalError _ => simp [hEv] at hCall

private theorem evalGcMapRoots_sound {prog : CoreProgram} {newUid : Int} {fwd : List (Nat × Nat)} {e : Ty}
    (roots : List Val) (hRoots : ∀ v ∈ roots, ValHasTyCore prog v (.gcId e)) :
    match evalGcMapRoots newUid fwd roots with
    | .ok mapped => ∀ v ∈ mapped, ValHasTyCore prog v (.gcId e)
    | .error res => StepHasTy prog res (.tuple [.gcArena e, .array (.gcId e)]) := by
  induction roots with
  | nil => simp [evalGcMapRoots]
  | cons rv rest ih =>
    have hrv := hRoots rv (List.Mem.head _)
    cases hrv with
    | gcId _ rIdx _ =>
      simp only [evalGcMapRoots]
      cases fwd.find? (fun x => x.1 == rIdx.toNat) with
      | none => simp
      | some pair =>
        dsimp only
        have hRest := ih (fun v hv => hRoots v (List.Mem.tail _ hv))
        cases hM : evalGcMapRoots newUid fwd rest with
        | error errRes => simp only [hM] at hRest ⊢; exact hRest
        | ok restMapped =>
          simp only [hM] at hRest ⊢
          intro v hv; cases hv with
          | head => exact .gcId newUid (Int.ofNat pair.2) e
          | tail _ ht => exact hRest v ht

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hNd : xs.Nodup) (hNotMem : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hNd
    simp only [List.mem_cons, not_or] at hNotMem
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨hNd.1, fun heq => hNotMem.1 heq.symm⟩, ih hNd.2 hNotMem.2⟩

private theorem stepHasTy_ite {prog : CoreProgram} {c : Bool} {r1 r2 : StepResult} {ty : Ty}
    (h1 : StepHasTy prog r1 ty) (h2 : StepHasTy prog r2 ty) :
    StepHasTy prog (if c = true then r1 else r2) ty := by
  cases c <;> assumption

/-- **Core IR Primitive-Call Type Soundness (`evalPrimCall_type_sound`):**
    Covers every pure `CorePrimOp` (`Vec2/3/4`, `Arena`, `SlotMap`, `CompactSlotMap`,
    `SecondaryMap`, `GcArena` including `compact`, `Par.join`/`Par.map`, `Array`, `Slice`,
    `String`/`StrSlice`). Well-typed arguments NEVER produce `.internalError` and preserve
    `ValHasTy` (including `SlotMap`/`CompactSlotMap` freelist & `Nodup` invariants). -/
theorem evalPrimCall_type_sound {prog : CoreProgram} {step : EvalStep} (ids : ContainerIds)
    (hProg : PureProgWellTyped prog)
    (hStep : ∀ s Γ env e ty, EnvHasTy prog env Γ -> PureExprHasTy prog Γ TagCtx.empty e ty ->
      StepHasTy prog (step s env e) ty)
    {op : CorePrimOp} {argVals : List Val} {argTys : List Ty} {retTy : Ty}
    (hArgs : ListValHasTy prog argVals argTys)
    (hOp : PurePrimOpHasTy prog op argTys retTy) :
    StepHasTy prog (evalPrimCall prog step ids op argVals retTy) retTy := by
  cases op with
  | vecNew dim =>
    cases dim with
    | zero => exact False.elim hOp
    | succ d1 =>
      cases d1 with
      | zero => exact False.elim hOp
      | succ d2 =>
        cases d2 with
        | zero =>
          rcases hOp with ⟨t1, t2, rfl, h1, h2, hR⟩
          rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
          rw [h1] at hv1; rw [h2] at hv2
          cases hv1 with | float32 x _ => cases hv2 with | float32 y _ =>
            apply stepHasTy_withIds.mpr; exact resultHasTy_checkFiniteVec2 hR
        | succ d3 =>
          cases d3 with
          | zero =>
            rcases hOp with ⟨t1, t2, t3, rfl, h1, h2, h3, hR⟩
            rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
            rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
            cases hv1 with | float32 x _ => cases hv2 with | float32 y _ => cases hv3 with | float32 z _ =>
              apply stepHasTy_withIds.mpr; exact resultHasTy_checkFiniteVec3 hR
          | succ d4 =>
            cases d4 with
            | zero =>
              rcases hOp with ⟨t1, t2, t3, t4, rfl, h1, h2, h3, h4, hR⟩
              rcases listValHasTy_inv4 hArgs with ⟨v1, v2, v3, v4, rfl, hv1, hv2, hv3, hv4⟩
              rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3; rw [h4] at hv4
              cases hv1 with | float32 x _ => cases hv2 with | float32 y _ => cases hv3 with | float32 z _ => cases hv4 with | float32 w _ =>
                apply stepHasTy_withIds.mpr; exact resultHasTy_checkFiniteVec4 hR
            | succ _ => exact False.elim hOp
  | arenaTryGet =>
    rcases hOp with ⟨e1, e2, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | arena uid es _ hEs => cases hv2 with | arenaId idUid idx _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : es[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some v =>
          exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hEs v (List.mem_of_getElem? hGet)) .nil)
  | arenaNext =>
    rcases hOp with ⟨e1, e2, t1, mn, tId, rfl, h1, rfl, hC0, hC1, hId⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1
    cases hv1 with | arena uid es _ _ =>
      cases hv2 with
      | ctorUnboxed _ madt inner _ hF hRepr _ => exact absurd hRepr ((hC0 madt hF).1 inner)
      | ctorRegistered _ _ _ _ prev _ _ _ _ _ | ctorBuiltin _ _ prev _ =>
        simp only [evalPrimCall]
        split
        · exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hId.symm ▸ ValHasTyCore.arenaId _ _ _) .nil)
        · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | slotMapGet =>
    rcases hOp with ⟨e1, e2, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | slotMap uid slots freeList liveLen _ hSlots _ _ => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : slots[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
          | some v =>
            dsimp only
            split
            · exact valHasTy_ctor_of_adtHasCtor hC1
                (.cons (hOut.symm ▸ hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl) .nil)
            · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | slotMapNext =>
    rcases hOp with ⟨e1, e2, t1, mn, tId, rfl, h1, rfl, hC0, hC1, hId⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1
    cases hv1 with | slotMap uid slots freeList liveLen _ _ _ _ =>
      cases hv2 with
      | ctorUnboxed _ madt inner _ hF hRepr _ => exact absurd hRepr ((hC0 madt hF).1 inner)
      | ctorRegistered _ _ _ _ prev _ _ _ _ _ | ctorBuiltin _ _ prev _ =>
        simp only [evalPrimCall]
        split
        · exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hId.symm ▸ ValHasTyCore.slotId _ _ _ _) .nil)
        · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | slotMapSet =>
    rcases hOp with ⟨e1, e2, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | slotMap uid slots freeList liveLen _ hSlots hFree hNd => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
          exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
            exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
          | some oldV =>
            dsimp only
            split
            · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
              refine .tuple _ _ (.cons (.slotMap uid (slots.set idx.toNat (slotGen, some v3)) freeList liveLen e1 ?_ ?_ hNd) (.cons (.bool true) .nil))
              · intro q hq w hw
                rcases mem_set_or hq with rfl | hOld
                · injection hw with heq; subst heq; exact hv3
                · exact hSlots q hOld w hw
              · intro r hr
                rcases hFree r hr with ⟨g, hgr⟩
                have hNe : r ≠ idx.toNat := by
                  intro heq; subst heq; rw [hGet] at hgr; cases hgr
                exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
            · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
              exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
  | slotMapUpdate =>
    rcases hOp with ⟨e1, e2, t1, t2, t3, p, r, rfl, h1, h2, h3, hp, hr, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | slotMap uid slots freeList liveLen _ hSlots hFree hNd => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
          exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
        | some pair =>
          rcases pair with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
            exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
          | some oldV =>
            dsimp only
            split
            · have hOldTy := hSlots (slotGen, some oldV) (List.mem_of_getElem? hGet) oldV rfl
              have hCall := evalCloStep_type_sound ids hProg hStep hv3 (.cons (hp.symm ▸ hOldTy) .nil)
              cases hEv : evalCloStep prog step ids v3 [oldV] with
              | ok next newVal =>
                simp only [hEv, stepHasTy_ok] at hCall ⊢
                unfold ValHasTy at hCall ⊢; rw [hr] at hCall; rw [hR]
                refine .tuple _ _ (.cons (.slotMap uid (slots.set idx.toNat (slotGen, some newVal)) freeList liveLen e1 ?_ ?_ hNd) (.cons (.bool true) .nil))
                · intro q hq w hw
                  rcases mem_set_or hq with rfl | hOld
                  · injection hw with heq; subst heq; exact hCall
                  · exact hSlots q hOld w hw
                · intro rf hrf
                  rcases hFree rf hrf with ⟨g, hgr⟩
                  have hNe : rf ≠ idx.toNat := by
                    intro heq; subst heq; rw [hGet] at hgr; cases hgr
                  exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
              | trap _ | outOfSteps => trivial
              | internalError _ => simp [hEv] at hCall
            · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
              exact .tuple _ _ (.cons (.slotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
  | slotMapRemove =>
    rcases hOp with ⟨e1, e2, t1, t2, tSm, mn, tOut, rfl, h1, h2, rfl, hSm, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | slotMap uid slots freeList liveLen _ hSlots hFree hNd => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
        exact .tuple _ _ (.cons (hSm.symm ▸ .slotMap uid slots freeList liveLen e1 hSlots hFree hNd)
          (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
          exact .tuple _ _ (.cons (hSm.symm ▸ .slotMap uid slots freeList liveLen e1 hSlots hFree hNd)
            (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
        | some pair =>
          rcases pair with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
            exact .tuple _ _ (.cons (hSm.symm ▸ .slotMap uid slots freeList liveLen e1 hSlots hFree hNd)
              (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
          | some v =>
            dsimp only
            have hvTy := hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl
            have hIdxLt : idx.toNat < slots.length :=
              Decidable.byContradiction fun hGe => by
                have hNone : slots[idx.toNat]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
                rw [hNone] at hGet; cases hGet
            have hNotInFree : idx.toNat ∉ freeList := by
              intro hMem
              rcases hFree _ hMem with ⟨g, hgr⟩
              rw [hGet] at hgr; cases hgr
            split
            · split
              · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
                refine .tuple _ _ (.cons (hSm.symm ▸ .slotMap uid (slots.set idx.toNat (slotGen, none)) freeList (liveLen - 1) e1 ?_ ?_ hNd)
                  (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hvTy) .nil)) .nil))
                · intro q hq w hw
                  rcases mem_set_or hq with rfl | hOld
                  · cases hw
                  · exact hSlots q hOld w hw
                · intro rf hrf
                  rcases hFree rf hrf with ⟨g, hgr⟩
                  have hNe : rf ≠ idx.toNat := fun heq => hNotInFree (heq ▸ hrf)
                  exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
              · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
                refine .tuple _ _ (.cons (hSm.symm ▸ .slotMap uid (slots.set idx.toNat (slotGen + 1, none)) (freeList ++ [idx.toNat]) (liveLen - 1) e1 ?_ ?_ (nodup_append_singleton hNd hNotInFree))
                  (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hvTy) .nil)) .nil))
                · intro q hq w hw
                  rcases mem_set_or hq with rfl | hOld
                  · cases hw
                  · exact hSlots q hOld w hw
                · intro rf hrf
                  rcases List.mem_append.mp hrf with hOld | hNew
                  · rcases hFree rf hOld with ⟨g, hgr⟩
                    have hNe : rf ≠ idx.toNat := fun heq => hNotInFree (heq ▸ hOld)
                    exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
                  · rw [List.mem_singleton] at hNew; subst hNew
                    exact ⟨slotGen + 1, List.getElem?_set_self hIdxLt⟩
            · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
              exact .tuple _ _ (.cons (hSm.symm ▸ .slotMap uid slots freeList liveLen e1 hSlots hFree hNd)
                (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
  | slotMapDrain =>
    rcases hOp with ⟨e, t1, t2, t3, p1, p2, r, rfl, h1, h3, hp1, hp2, hr, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h3] at hv3
    cases hv1 with | slotMap uid slots freeList liveLen _ hSlots _ _ =>
      have hRes := evalSlotMapDrainLoop_type_sound ids hProg hStep hv3 hp1 hp2 hr slots hSlots v2 hv2
      cases hEv : evalSlotMapDrainLoop prog step ids v3 slots v2 with
      | ok next v =>
        simp only [evalPrimCall, hEv, stepHasTy_ok] at hRes ⊢
        unfold ValHasTy at hRes ⊢; rw [hR]; exact hRes
      | trap _ | outOfSteps => simp [evalPrimCall, hEv]
      | internalError _ => simp [hEv] at hRes
  | compactSlotMapGet =>
    rcases hOp with ⟨e1, e2, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | compactSlotMap uid slots freeList liveLen _ hSlots _ _ => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : slots[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
          | some v =>
            dsimp only
            split
            · exact valHasTy_ctor_of_adtHasCtor hC1
                (.cons (hOut.symm ▸ hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl) .nil)
            · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | compactSlotMapNext =>
    rcases hOp with ⟨e1, e2, t1, mn, tId, rfl, h1, rfl, hC0, hC1, hId⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1
    cases hv1 with | compactSlotMap uid slots freeList liveLen _ _ _ _ =>
      cases hv2 with
      | ctorUnboxed _ madt inner _ hF hRepr _ => exact absurd hRepr ((hC0 madt hF).1 inner)
      | ctorRegistered _ _ _ _ prev _ _ _ _ _ | ctorBuiltin _ _ prev _ =>
        simp only [evalPrimCall]
        split
        · exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hId.symm ▸ ValHasTyCore.compactSlotId _ _ _ _) .nil)
        · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | compactSlotMapSet =>
    rcases hOp with ⟨e1, e2, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | compactSlotMap uid slots freeList liveLen _ hSlots hFree hNd => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
          exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
            exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
          | some oldV =>
            dsimp only
            split
            · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
              refine .tuple _ _ (.cons (.compactSlotMap uid (slots.set idx.toNat (slotGen, some v3)) freeList liveLen e1 ?_ ?_ hNd) (.cons (.bool true) .nil))
              · intro q hq w hw
                rcases mem_set_or hq with rfl | hOld
                · injection hw with heq; subst heq; exact hv3
                · exact hSlots q hOld w hw
              · intro r hr
                rcases hFree r hr with ⟨g, hgr⟩
                have hNe : r ≠ idx.toNat := by
                  intro heq; subst heq; rw [hGet] at hgr; cases hgr
                exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
            · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
              exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
  | compactSlotMapUpdate =>
    rcases hOp with ⟨e1, e2, t1, t2, t3, p, r, rfl, h1, h2, h3, hp, hr, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | compactSlotMap uid slots freeList liveLen _ hSlots hFree hNd => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
          exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
        | some pair =>
          rcases pair with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
            exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
          | some oldV =>
            dsimp only
            split
            · have hOldTy := hSlots (slotGen, some oldV) (List.mem_of_getElem? hGet) oldV rfl
              have hCall := evalCloStep_type_sound ids hProg hStep hv3 (.cons (hp.symm ▸ hOldTy) .nil)
              cases hEv : evalCloStep prog step ids v3 [oldV] with
              | ok next newVal =>
                simp only [hEv, stepHasTy_ok] at hCall ⊢
                unfold ValHasTy at hCall ⊢; rw [hr] at hCall; rw [hR]
                refine .tuple _ _ (.cons (.compactSlotMap uid (slots.set idx.toNat (slotGen, some newVal)) freeList liveLen e1 ?_ ?_ hNd) (.cons (.bool true) .nil))
                · intro q hq w hw
                  rcases mem_set_or hq with rfl | hOld
                  · injection hw with heq; subst heq; exact hCall
                  · exact hSlots q hOld w hw
                · intro rf hrf
                  rcases hFree rf hrf with ⟨g, hgr⟩
                  have hNe : rf ≠ idx.toNat := by
                    intro heq; subst heq; rw [hGet] at hgr; cases hgr
                  exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
              | trap _ | outOfSteps => trivial
              | internalError _ => simp [hEv] at hCall
            · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
              exact .tuple _ _ (.cons (.compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd) (.cons (.bool false) .nil))
  | compactSlotMapRemove =>
    rcases hOp with ⟨e1, e2, t1, t2, tSm, mn, tOut, rfl, h1, h2, rfl, hSm, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | compactSlotMap uid slots freeList liveLen _ hSlots hFree hNd => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
        exact .tuple _ _ (.cons (hSm.symm ▸ .compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd)
          (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
          exact .tuple _ _ (.cons (hSm.symm ▸ .compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd)
            (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
        | some pair =>
          rcases pair with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
            exact .tuple _ _ (.cons (hSm.symm ▸ .compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd)
              (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
          | some v =>
            dsimp only
            have hvTy := hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl
            have hIdxLt : idx.toNat < slots.length :=
              Decidable.byContradiction fun hGe => by
                have hNone : slots[idx.toNat]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
                rw [hNone] at hGet; cases hGet
            have hNotInFree : idx.toNat ∉ freeList := by
              intro hMem
              rcases hFree _ hMem with ⟨g, hgr⟩
              rw [hGet] at hgr; cases hgr
            split
            · split
              · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
                refine .tuple _ _ (.cons (hSm.symm ▸ .compactSlotMap uid (slots.set idx.toNat (slotGen, none)) freeList (liveLen - 1) e1 ?_ ?_ hNd)
                  (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hvTy) .nil)) .nil))
                · intro q hq w hw
                  rcases mem_set_or hq with rfl | hOld
                  · cases hw
                  · exact hSlots q hOld w hw
                · intro rf hrf
                  rcases hFree rf hrf with ⟨g, hgr⟩
                  have hNe : rf ≠ idx.toNat := fun heq => hNotInFree (heq ▸ hrf)
                  exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
              · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
                refine .tuple _ _ (.cons (hSm.symm ▸ .compactSlotMap uid (slots.set idx.toNat (slotGen + 1, none)) (freeList ++ [idx.toNat]) (liveLen - 1) e1 ?_ ?_ (nodup_append_singleton hNd hNotInFree))
                  (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hvTy) .nil)) .nil))
                · intro q hq w hw
                  rcases mem_set_or hq with rfl | hOld
                  · cases hw
                  · exact hSlots q hOld w hw
                · intro rf hrf
                  rcases List.mem_append.mp hrf with hOld | hNew
                  · rcases hFree rf hOld with ⟨g, hgr⟩
                    have hNe : rf ≠ idx.toNat := fun heq => hNotInFree (heq ▸ hOld)
                    exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
                  · rw [List.mem_singleton] at hNew; subst hNew
                    exact ⟨slotGen + 1, List.getElem?_set_self hIdxLt⟩
            · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
              exact .tuple _ _ (.cons (hSm.symm ▸ .compactSlotMap uid slots freeList liveLen e1 hSlots hFree hNd)
                (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
  | compactSlotMapDrain =>
    rcases hOp with ⟨e, t1, t2, t3, p1, p2, r, rfl, h1, h3, hp1, hp2, hr, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h3] at hv3
    cases hv1 with | compactSlotMap uid slots freeList liveLen _ hSlots _ _ =>
      have hRes := evalSlotMapDrainLoop_type_sound ids hProg hStep hv3 hp1 hp2 hr slots hSlots v2 hv2
      cases hEv : evalSlotMapDrainLoop prog step ids v3 slots v2 with
      | ok next v =>
        simp only [evalPrimCall, hEv, stepHasTy_ok] at hRes ⊢
        unfold ValHasTy at hRes ⊢; rw [hR]; exact hRes
      | trap _ | outOfSteps => simp [evalPrimCall, hEv]
      | internalError _ => simp [hEv] at hRes
  | secMapSet =>
    rcases hOp with ⟨k, vTy, e2, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | secondaryMap uid slots liveLen _ _ hSlots => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · trivial
      · generalize hPad : (if slots.length ≥ idx.toNat + 1 then slots else slots ++ List.replicate (idx.toNat + 1 - slots.length) (-1, none)) = padded
        have hPadTy : ∀ p ∈ padded, ∀ w, p.2 = some w -> ValHasTyCore prog w (stripBorrows vTy) := by
          intro p hp w hw
          rw [← hPad] at hp
          split at hp
          · exact hSlots p hp w hw
          · rcases List.mem_append.mp hp with hOld | hRep
            · exact hSlots p hOld w hw
            · rw [List.mem_replicate] at hRep
              rw [hRep.2] at hw; cases hw
        cases padded[idx.toNat]? with
        | none => trivial
        | some pair =>
          rcases pair with ⟨slotGen, oldOpt⟩
          dsimp only
          split
          · trivial
          · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
            refine .secondaryMap uid (padded.set idx.toNat (gen, some v3)) _ k vTy ?_
            intro q hq w hw
            rcases mem_set_or hq with rfl | hOld
            · injection hw with heq; subst heq; exact hv3
            · exact hPadTy q hOld w hw
  | secMapGet =>
    rcases hOp with ⟨k, vTy, e2, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | secondaryMap uid slots liveLen _ _ hSlots => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : slots[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
          | some v =>
            dsimp only
            split
            · exact valHasTy_ctor_of_adtHasCtor hC1
                (.cons (hOut.symm ▸ hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl) .nil)
            · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | secMapRemove =>
    rcases hOp with ⟨k, vTy, e2, t1, t2, tSec, mn, tOut, rfl, h1, h2, rfl, hSec, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | secondaryMap uid slots liveLen _ _ hSlots => cases hv2 with | slotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
        exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
          (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
          exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
            (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
            exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
              (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
          | some v =>
            dsimp only
            have hvTy := hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl
            split
            · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
              refine .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid (slots.set idx.toNat (slotGen, none)) (liveLen - 1) k vTy ?_)
                (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hvTy) .nil)) .nil))
              intro q hq w hw
              rcases mem_set_or hq with rfl | hOld
              · cases hw
              · exact hSlots q hOld w hw
            · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
              exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
                (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
  | compactSecMapSet =>
    rcases hOp with ⟨k, vTy, e2, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | secondaryMap uid slots liveLen _ _ hSlots => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · trivial
      · generalize hPad : (if slots.length ≥ idx.toNat + 1 then slots else slots ++ List.replicate (idx.toNat + 1 - slots.length) (-1, none)) = padded
        have hPadTy : ∀ p ∈ padded, ∀ w, p.2 = some w -> ValHasTyCore prog w (stripBorrows vTy) := by
          intro p hp w hw
          rw [← hPad] at hp
          split at hp
          · exact hSlots p hp w hw
          · rcases List.mem_append.mp hp with hOld | hRep
            · exact hSlots p hOld w hw
            · rw [List.mem_replicate] at hRep
              rw [hRep.2] at hw; cases hw
        cases padded[idx.toNat]? with
        | none => trivial
        | some pair =>
          rcases pair with ⟨slotGen, oldOpt⟩
          dsimp only
          split
          · trivial
          · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
            refine .secondaryMap uid (padded.set idx.toNat (gen, some v3)) _ k vTy ?_
            intro q hq w hw
            rcases mem_set_or hq with rfl | hOld
            · injection hw with heq; subst heq; exact hv3
            · exact hPadTy q hOld w hw
  | compactSecMapGet =>
    rcases hOp with ⟨k, vTy, e2, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | secondaryMap uid slots liveLen _ _ hSlots => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : slots[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
          | some v =>
            dsimp only
            split
            · exact valHasTy_ctor_of_adtHasCtor hC1
                (.cons (hOut.symm ▸ hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl) .nil)
            · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
  | compactSecMapRemove =>
    rcases hOp with ⟨k, vTy, e2, t1, t2, tSec, mn, tOut, rfl, h1, h2, rfl, hSec, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | secondaryMap uid slots liveLen _ _ hSlots => cases hv2 with | compactSlotId idUid idx gen _ =>
      simp only [evalPrimCall]
      split
      · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
        exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
          (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
      · cases hGet : slots[idx.toNat]? with
        | none =>
          simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
          exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
            (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
        | some p =>
          rcases p with ⟨slotGen, ov⟩
          cases ov with
          | none =>
            simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
            exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
              (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
          | some v =>
            dsimp only
            have hvTy := hSlots (slotGen, some v) (List.mem_of_getElem? hGet) v rfl
            split
            · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
              refine .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid (slots.set idx.toNat (slotGen, none)) (liveLen - 1) k vTy ?_)
                (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hvTy) .nil)) .nil))
              intro q hq w hw
              rcases mem_set_or hq with rfl | hOld
              · cases hw
              · exact hSlots q hOld w hw
            · simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
              exact .tuple _ _ (.cons (hSec.symm ▸ .secondaryMap uid slots liveLen k vTy hSlots)
                (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
  | gcArenaTryGet =>
    rcases hOp with ⟨e1, e2, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | gcArena uid es _ hEs => cases hv2 with | gcId idUid idx _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : es[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some v =>
          exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hEs v (List.mem_of_getElem? hGet)) .nil)
  | gcArenaSet =>
    rcases hOp with ⟨e1, e2, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | gcArena uid es _ hEs => cases hv2 with | gcId idUid idx _ =>
      simp only [evalPrimCall]
      split
      · trivial
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        refine .gcArena uid (es.set idx.toNat v3) e1 ?_
        intro v hv
        rcases mem_set_or hv with rfl | hOld
        · exact hv3
        · exact hEs v hOld
  | gcArenaCompact =>
    rcases hOp with ⟨e, rElem, ce, t1, t2, t3, t4, cp, cr, rp1, rp2, rr, rfl, h1, h2, hrElem, h3, hcp, hcr, hce, h4, hrp1, hrp2, hrr, hR⟩
    rcases listValHasTy_inv4 hArgs with ⟨v1, v2, v3, v4, rfl, hv1, hv2, hv3, hv4⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3; rw [h4] at hv4
    cases hv1 with | gcArena oldUid elems _ hElems =>
      cases hv2 with | array rootVals _ hRoots =>
        have hRoots' : ∀ v ∈ rootVals, ValHasTyCore prog v (.gcId e) := by
          intro v hv; have := hRoots v hv; rwa [hrElem] at this
        have hAdd0 := evalGcAddNode_list_sound (oldUid := oldUid) (oldLen := elems.length)
          rootVals hRoots' ([], [], [])
        simp only [evalPrimCall]
        cases ha : ids.advance .gcArenaNew with
        | none => trivial
        | some reserved =>
          cases hFold0 : rootVals.foldlM (fun (f, o, q) r => evalGcAddNode oldUid elems.length f o q r) ([], [], []) with
          | error res =>
            simp only [hFold0] at hAdd0
            cases res <;> simp only [stepHasTy_ok, stepHasTy_trap, stepHasTy_oos, stepHasTy_err] at hAdd0 ⊢
            unfold ValHasTy at hAdd0 ⊢; rw [hR]; exact hAdd0
          | ok triple0 =>
            rcases triple0 with ⟨fwd0, ord0, q0⟩
            dsimp only
            have hBfs := evalGcBfs_sound reserved (oldUid := oldUid) hProg hStep hElems hv3 hcp hcr hce (elems.length + rootVals.length + 16) fwd0 ord0 q0
            cases hBfsRes : evalGcBfs prog step reserved oldUid elems v3 (elems.length + rootVals.length + 16) fwd0 ord0 q0 with
            | error res =>
              simp only [hBfsRes] at hBfs
              cases res <;> simp only [stepHasTy_ok, stepHasTy_trap, stepHasTy_oos, stepHasTy_err] at hBfs ⊢
              unfold ValHasTy at hBfs ⊢; rw [hR]; exact hBfs
            | ok pairFin =>
              rcases pairFin with ⟨afterBfs, fwdFin, ordFin⟩
              dsimp only
              have hRemapTy : ValHasTyCore prog (.gcRemapFn oldUid (Int.ofNat ids.arena) fwdFin) (.fn [.gcId e] (.gcId e)) :=
                .gcRemapFn oldUid (Int.ofNat ids.arena) fwdFin e
              have hBuild := evalGcBuildNew_sound afterBfs hProg hStep hElems hv4 hrp1 hrp2 hrr hRemapTy ordFin [] (fun _ h => by cases h)
              cases hBuildRes : evalGcBuildNew prog step afterBfs elems v4 (.gcRemapFn oldUid (Int.ofNat ids.arena) fwdFin) ordFin [] with
              | error res =>
                simp only [hBuildRes] at hBuild
                cases res <;> simp only [stepHasTy_ok, stepHasTy_trap, stepHasTy_oos, stepHasTy_err] at hBuild ⊢
                unfold ValHasTy at hBuild ⊢; rw [hR]; exact hBuild
              | ok newElems =>
                rcases newElems with ⟨finish, newElems⟩
                dsimp only
                simp only [hBuildRes] at hBuild
                have hMap := evalGcMapRoots_sound (newUid := Int.ofNat ids.arena) (fwd := fwdFin) rootVals hRoots'
                cases hMapRes : evalGcMapRoots (Int.ofNat ids.arena) fwdFin rootVals with
                | error res =>
                  simp only [hMapRes] at hMap
                  cases res <;> simp only [stepHasTy_ok, stepHasTy_trap, stepHasTy_oos, stepHasTy_err] at hMap ⊢
                  unfold ValHasTy at hMap ⊢; rw [hR]; exact hMap
                | ok newRoots =>
                  simp only [hMapRes] at hMap
                  simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
                  exact .tuple _ _ (.cons (.gcArena (Int.ofNat ids.arena) newElems e hBuild)
                    (.cons (.array newRoots (.gcId e) (fun v hv => by simpa [stripBorrows] using hMap v hv)) .nil))
  | parJoin =>
    rcases hOp with ⟨t1, t2, p1, r1, p2, r2, rfl, h1, hp1, h2, hp2, hR⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    have hC1 := evalCloStep_type_sound ids hProg hStep hv1 (.cons (hp1.symm ▸ ValHasTyCore.unit) .nil)
    simp only [evalPrimCall]
    cases hE1 : evalCloStep prog step ids v1 [.unit] with
    | ok next rVal1 =>
      simp only [hE1, stepHasTy_ok] at hC1
      dsimp only
      have hC2 := evalCloStep_type_sound next hProg hStep hv2 (.cons (hp2.symm ▸ ValHasTyCore.unit) .nil)
      cases hE2 : evalCloStep prog step next v2 [.unit] with
      | ok finish rVal2 =>
        simp only [hE2, stepHasTy_ok] at hC2 ⊢
        unfold ValHasTy at hC1 hC2 ⊢; rw [hR]
        exact .tuple [rVal1, rVal2] [r1, r2] (.cons hC1 (.cons hC2 .nil))
      | trap _ | outOfSteps => trivial
      | internalError _ => simp [hE2] at hC2
    | trap _ | outOfSteps => trivial
    | internalError _ => simp [hE1] at hC1
  | parMap =>
    rcases hOp with ⟨e, t1, t2, p, r, eOut, rfl, h1, h2, hp, hR, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | array elems _ hElems =>
      have hRes := evalParMapLoop_type_sound ids hProg hStep hv2 hp hOut elems hElems [] (fun _ h => by cases h)
      cases hEv : evalParMapLoop prog step ids v2 elems [] with
      | ok next v =>
        simp only [evalPrimCall, hEv, stepHasTy_ok] at hRes ⊢
        unfold ValHasTy at hRes ⊢; simp only [stripBorrows] at hRes; rw [hR]; exact hRes
      | trap _ | outOfSteps => simp [evalPrimCall, hEv]
      | internalError _ => simp [hEv] at hRes
  | taskScope | taskScopeWith | taskSpawn | chanSelect2 | chanSelect2Timeout | consoleReadLineCancel | processRunCancel | processRunBytes | processSpawn | processWriteStdin | processCloseStdin | processReadStdout | processReadStderr | processKill | processWaitCancel | processClose | dirCwd | fileIsDir | fileStat | fileSeek | fileTryLock | envAll | trapCatchPure => exact False.elim hOp
  | arrayPop =>
    rcases hOp with ⟨e, t1, tArr, mn, tOut, rfl, h1, rfl, hArr, hC0, hC1, hOut⟩
    rcases listValHasTy_inv1 hArgs with ⟨v1, rfl, hv1⟩
    rw [h1] at hv1
    cases hv1 with | array es _ hEs =>
      simp only [evalPrimCall]
      cases hRev : es.reverse with
      | nil =>
        simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
        exact .tuple _ _ (.cons (hArr.symm ▸ .array [] e (fun _ h => by cases h))
          (.cons (valHasTy_ctor_of_adtHasCtor hC0 .nil) .nil))
      | cons last revInit =>
        have hLastMem : last ∈ es := List.mem_reverse.mp (by rw [hRev]; exact List.Mem.head _)
        have hInitMem : ∀ v ∈ revInit.reverse, v ∈ es := fun v hv =>
          List.mem_reverse.mp (by rw [hRev]; exact List.Mem.tail _ (List.mem_reverse.mp hv))
        simp only [stepHasTy_ok]; unfold ValHasTy; simp only [stripBorrows]
        exact .tuple _ _ (.cons (hArr.symm ▸ .array revInit.reverse e (fun v hv => hEs v (hInitMem v hv)))
          (.cons (valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hEs last hLastMem) .nil)) .nil))
  | arrayReplace =>
    rcases hOp with ⟨e, t1, t2, t3, tArr, tOut, rfl, h1, h2, h3, hR, hArr, hOut⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | array es _ hEs => cases hv2 with | int idx _ =>
      simp only [evalPrimCall]
      split
      · trivial
      · cases hGet : es[idx.toNat]? with
        | none => trivial
        | some oldVal =>
          simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
          refine .tuple _ _ (.cons (hArr.symm ▸ .array (es.set idx.toNat v3) e ?_) (.cons (hOut.symm ▸ hEs oldVal (List.mem_of_getElem? hGet)) .nil))
          intro v hv
          rcases mem_set_or hv with rfl | hOld
          · exact hv3
          · exact hEs v hOld
  | arraySlice =>
    rcases hOp with ⟨e, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | array es _ hEs => cases hv2 with | int s _ => cases hv3 with | int eIdx _ =>
      simp only [evalPrimCall]
      split
      · trivial
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        exact .slice _ e (fun v hv => hEs v (List.mem_of_mem_drop (List.mem_of_mem_take hv)))
  | arrayTrySlice =>
    rcases hOp with ⟨e, t1, t2, t3, mn, tOut, rfl, h1, h2, h3, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | array es _ hEs => cases hv2 with | int s _ => cases hv3 with | int eIdx _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · exact valHasTy_ctor_of_adtHasCtor hC1
          (.cons (hOut.symm ▸ .slice _ e (fun v hv => hEs v (List.mem_of_mem_drop (List.mem_of_mem_take hv)))) .nil)
  | sliceTryGet =>
    rcases hOp with ⟨e, t1, t2, mn, tOut, rfl, h1, h2, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | slice es _ hEs => cases hv2 with | int idx _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases hGet : es[idx.toNat]? with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some v => exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ hEs v (List.mem_of_getElem? hGet)) .nil)
  | sliceSub =>
    rcases hOp with ⟨e, t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | slice es _ hEs => cases hv2 with | int s _ => cases hv3 with | int eIdx _ =>
      simp only [evalPrimCall]
      split
      · trivial
      · simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]
        exact .slice _ e (fun v hv => hEs v (List.mem_of_mem_drop (List.mem_of_mem_take hv)))
  | sliceTrySub =>
    rcases hOp with ⟨e, t1, t2, t3, mn, tOut, rfl, h1, h2, h3, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | slice es _ hEs => cases hv2 with | int s _ => cases hv3 with | int eIdx _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · exact valHasTy_ctor_of_adtHasCtor hC1
          (.cons (hOut.symm ▸ .slice _ e (fun v hv => hEs v (List.mem_of_mem_drop (List.mem_of_mem_take hv)))) .nil)
  | stringSlice =>
    rcases hOp with ⟨t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | string s => cases hv2 with | int st _ => cases hv3 with | int en _ =>
      simp only [evalPrimCall]
      apply stepHasTy_ite
      · trivial
      · cases String.fromUTF8? (s.toUTF8.extract st.toNat en.toNat) with
        | none => trivial
        | some sub => simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]; exact .strSlice sub
  | stringTrySlice =>
    rcases hOp with ⟨t1, t2, t3, mn, tOut, rfl, h1, h2, h3, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | string s => cases hv2 with | int st _ => cases hv3 with | int en _ =>
      simp only [evalPrimCall]
      apply stepHasTy_ite
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases String.fromUTF8? (s.toUTF8.extract st.toNat en.toNat) with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some sub => exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ ValHasTyCore.strSlice sub) .nil)
  | strSliceSub =>
    rcases hOp with ⟨t1, t2, t3, rfl, h1, h2, h3, hR⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | strSlice s => cases hv2 with | int st _ => cases hv3 with | int en _ =>
      simp only [evalPrimCall]
      apply stepHasTy_ite
      · trivial
      · cases String.fromUTF8? (s.toUTF8.extract st.toNat en.toNat) with
        | none => trivial
        | some sub => simp only [stepHasTy_ok]; unfold ValHasTy; rw [hR]; exact .strSlice sub
  | strSliceTrySub =>
    rcases hOp with ⟨t1, t2, t3, mn, tOut, rfl, h1, h2, h3, rfl, hC0, hC1, hOut⟩
    rcases listValHasTy_inv3 hArgs with ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩
    rw [h1] at hv1; rw [h2] at hv2; rw [h3] at hv3
    cases hv1 with | strSlice s => cases hv2 with | int st _ => cases hv3 with | int en _ =>
      simp only [evalPrimCall]
      apply stepHasTy_ite
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · cases String.fromUTF8? (s.toUTF8.extract st.toNat en.toNat) with
        | none => exact valHasTy_ctor_of_adtHasCtor hC0 .nil
        | some sub => exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (hOut.symm ▸ ValHasTyCore.strSlice sub) .nil)
  | strSliceCharAt =>
    rcases hOp with ⟨t1, t2, mn, rfl, h1, h2, rfl, hC0, hC1⟩
    rcases listValHasTy_inv2 hArgs with ⟨v1, v2, rfl, hv1, hv2⟩
    rw [h1] at hv1; rw [h2] at hv2
    cases hv1 with | strSlice s => cases hv2 with | int idx _ =>
      simp only [evalPrimCall]
      split
      · exact valHasTy_ctor_of_adtHasCtor hC0 .nil
      · split
        · exact valHasTy_ctor_of_adtHasCtor hC1 (.cons (.char _) .nil)
        · exact valHasTy_ctor_of_adtHasCtor hC0 .nil

/-- **Core IR Type Soundness (`evalExpr_type_sound`):**
    Under a pure well-typed `CoreProgram`, evaluating any well-typed `CoreExpr` NEVER produces
    `.internalError`, and whenever it yields `.ok v`, `ValHasTy prog v ty` holds! -/
theorem evalExpr_type_sound
    (prog : CoreProgram) (hProg : PureProgWellTyped prog)
    (budget : Nat) (ids : ContainerIds) (Γ : TyEnv) (tctx : TagCtx) (env : ValEnv) (e : CoreExpr) (ty : Ty)
    (hEnv : EnvHasTy prog env Γ)
    (hTags : EnvMatchesTagCtx prog env tctx)
    (hExpr : PureExprHasTy prog Γ tctx e ty) :
    StepHasTy prog (evalExpr budget prog ids env e) ty := by
  induction budget generalizing ids Γ tctx env e ty with
  | zero => simp [evalExpr]
  | succ b' ih =>
    cases hExpr with
    | atom hA =>
      rcases evalAtom_type_sound hEnv hA with ⟨v, hvEval, hvTy⟩
      simp only [evalExpr, hvEval, EvalResult.withIds, stepHasTy_ok]; exact hvTy
    | stringLit =>
      exact ValHasTyCore.string _
    | unary hA hOp =>
      rcases evalAtom_type_sound hEnv hA with ⟨v, hvEval, hvTy⟩
      simp only [evalExpr, hvEval]
      split
      · trivial
      · apply stepHasTy_withIds.mpr; exact evalUnary_type_sound hvTy hOp
    | binary hL hR hOp =>
      rcases evalAtom_type_sound hEnv hL with ⟨lv, hlvEval, hlvTy⟩
      rcases evalAtom_type_sound hEnv hR with ⟨rv, hrvEval, hrvTy⟩
      simp only [evalExpr, hlvEval, hrvEval]
      apply stepHasTy_withIds.mpr; exact evalBinary_type_sound hlvTy hrvTy hOp
    | primCall hArgs hOp =>
      rcases evalAtoms_type_sound hEnv hArgs with ⟨argVals, hArgEv, hArgTys⟩
      simp only [evalExpr, hArgEv]
      exact evalPrimCall_type_sound ids hProg
        (fun s Γ' env' e' ty' hE' hT' => ih s Γ' TagCtx.empty env' e' ty' hE' (envMatchesTagCtx_empty prog _) hT')
        hArgTys hOp
    | callDirect hLook hArgs hRet =>
      rename_i fnName fn args
      rcases evalAtoms_type_sound hEnv hArgs with ⟨argVals, hArgEv, hArgTys⟩
      have hLen : args.length = fn.params.length := by
        have := listAtomHasTy_length hArgs; simpa using this
      simp only [evalExpr, hLook, hLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hArgEv]
      have hBody := hProg.1 fn (lookupFn_mem hLook)
      have hRes := ih ids fn.params TagCtx.empty _ fn.body fn.retTy
        (envHasTy_zip_params hArgTys) (envMatchesTagCtx_empty prog _) hBody
      cases hEv : evalExpr b' prog ids ((fn.params.map Prod.fst).zip argVals) fn.body with
      | ok next v =>
        simp only [hEv, stepHasTy_ok] at hRes ⊢
        unfold ValHasTy at hRes ⊢; rw [← hRet]; exact hRes
      | trap _ | outOfSteps => trivial
      | internalError _ => simp [hEv] at hRes
    | makeClosure hLook hCaps hFnTy =>
      rcases evalAtoms_type_sound hEnv hCaps with ⟨capVals, hCapEv, hCapTys⟩
      simp only [evalExpr, hCapEv, stepHasTy_ok]
      unfold ValHasTy; rw [hFnTy]
      exact .closure _ _ capVals hLook hCapTys
    | callClosure hCal hArgs hRet =>
      rename_i callee args paramTys retTy
      rcases evalAtom_type_sound hEnv hCal with ⟨cv, hcvEval, hcvTy⟩
      unfold ValHasTy at hcvTy; simp only [stripBorrows] at hcvTy
      cases hcvTy with
      | closure cloName clo capVals hCloLook hCapTys =>
        rcases evalAtoms_type_sound hEnv hArgs with ⟨argVals, hArgEv, hArgTys⟩
        have hCapLen : capVals.length = clo.captures.length := by
          have := listValHasTy_length hCapTys; simpa using this
        have hLen : args.length = clo.params.length := by
          have := listAtomHasTy_length hArgs; simpa using this
        simp only [evalExpr, hcvEval, hCloLook, hCapLen, hLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hArgEv]
        have hLenZip : ((clo.params.map Prod.fst).zip argVals).map Prod.fst = clo.params.map Prod.fst := by
          have hValLen : argVals.length = clo.params.length := by
            have := listValHasTy_length hArgTys; simpa using this
          have hMapZip : ∀ (ks : List String) (vs : List Val),
              ks.length = vs.length -> (ks.zip vs).map Prod.fst = ks := by
            intro ks; induction ks with
            | nil => intro vs _; simp
            | cons k rk ihk =>
              intro vs hkl
              cases vs with
              | nil => simp at hkl
              | cons v rv =>
                simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
                exact ihk rv (by simpa using hkl)
          exact hMapZip _ _ (by simp [hValLen])
        have hCallEnv : EnvHasTy prog
            (((clo.params.map Prod.fst).zip argVals) ++ ((clo.captures.map Prod.fst).zip capVals))
            (clo.params ++ clo.captures) :=
          envHasTy_append (envHasTy_zip_params hArgTys) (envHasTy_zip_params hCapTys) hLenZip
        have hBody := hProg.2 clo (lookupClo_mem hCloLook)
        have hRes := ih ids (clo.params ++ clo.captures) TagCtx.empty _ clo.body clo.retTy
          hCallEnv (envMatchesTagCtx_empty prog _) hBody
        cases hEv : evalExpr b' prog ids _ clo.body with
        | ok next v =>
          simp only [hEv, stepHasTy_ok] at hRes ⊢
          unfold ValHasTy at hRes ⊢; rw [← hRet]; exact hRes
        | trap _ | outOfSteps => trivial
        | internalError _ => simp [hEv] at hRes
      | gcRemapFn oldUid newUid fwd elem =>
        rcases evalAtoms_type_sound hEnv hArgs with ⟨argVals, hArgEv, hArgTys⟩
        cases hArgTys with
        | cons hArg0 hNil =>
          cases hNil
          simp only [stripBorrows] at hArg0
          cases hArg0 with
          | gcId idUid idx _ =>
            simp only [evalExpr, hcvEval, hArgEv]
            split
            · trivial
            · cases fwd.find? (fun x => x.1 == idx.toNat) with
              | none => trivial
              | some pair =>
                simp only [stepHasTy_ok]; unfold ValHasTy; rw [← hRet]; exact .gcId newUid (Int.ofNat pair.2) elem
    | makeTuple hElems hTy =>
      rcases evalAtoms_type_sound hEnv hElems with ⟨vals, hEv, hVs⟩
      simp only [evalExpr, hEv, stepHasTy_ok]
      unfold ValHasTy; rw [hTy]; exact .tuple vals _ hVs
    | tupleProj hT hGet hEq =>
      rcases evalAtom_type_sound hEnv hT with ⟨tv, htvEv, htvTy⟩
      unfold ValHasTy at htvTy; simp only [stripBorrows] at htvTy
      cases htvTy with
      | tuple vals _ hVs =>
        rcases listValHasTy_getElem hVs hGet with ⟨v, hvGet, hvTy⟩
        simp only [evalExpr, htvEv, hvGet, stepHasTy_ok]
        unfold ValHasTy at hvTy ⊢; rw [← hEq]; exact hvTy
    | makeRecord hFind hFs hTy =>
      rcases evalAtoms_type_sound hEnv hFs with ⟨vals, hEv, hVs⟩
      simp only [evalExpr, hEv, stepHasTy_ok]
      unfold ValHasTy; rw [hTy]; exact .record _ _ vals hFind hVs
    | recordProj hT hFind hGet hEq =>
      rename_i target mn mrec idx fname fty
      rcases evalAtom_type_sound hEnv hT with ⟨rv, hrvEv, hrvTy⟩
      unfold ValHasTy at hrvTy; simp only [stripBorrows] at hrvTy
      cases hrvTy with
      | record _ mrec' vals hFind' hVs =>
        rw [hFind] at hFind'; injection hFind' with hm; subst hm
        have hMapGet : (mrec.fields.map Prod.snd)[idx]? = some fty := by
          simp [List.getElem?_map, hGet]
        rcases listValHasTy_getElem hVs hMapGet with ⟨v, hvGet, hvTy⟩
        simp only [evalExpr, hrvEv, hvGet, stepHasTy_ok]
        unfold ValHasTy at hvTy ⊢; rw [← hEq]; exact hvTy
    | recordSetInPlace hT hFind hGet hVal hTy =>
      rename_i target mn mrec idx val fname fty
      rcases evalAtom_type_sound hEnv hT with ⟨rv, hrvEv, hrvTy⟩
      rcases evalAtom_type_sound hEnv hVal with ⟨nv, hnvEv, hnvTy⟩
      unfold ValHasTy at hrvTy; simp only [stripBorrows] at hrvTy
      cases hrvTy with
      | record _ mrec' vals hFind' hVs =>
        rw [hFind] at hFind'; injection hFind' with hm; subst hm
        have hMapGet : (mrec.fields.map Prod.snd)[idx]? = some fty := by
          simp [List.getElem?_map, hGet]
        have hLenVals : vals.length = mrec.fields.length := by
          have := listValHasTy_length hVs; simpa using this
        have hIdxLt : idx < vals.length := by
          rw [hLenVals]
          cases hlt : decide (idx < mrec.fields.length) with
          | true => exact of_decide_eq_true hlt
          | false =>
            have hge : mrec.fields.length ≤ idx := Nat.le_of_not_lt (of_decide_eq_false hlt)
            simp [List.getElem?_eq_none hge] at hGet
        have hNotGe : ¬(idx ≥ vals.length) := Nat.not_le.mpr hIdxLt
        simp only [evalExpr, hrvEv, hnvEv, hNotGe, ↓reduceIte, stepHasTy_ok]
        unfold ValHasTy; rw [hTy]
        exact .record mn mrec (vals.set idx nv) hFind (listValHasTy_set hVs hMapGet hnvTy)
    | makeCtorRegistered hFind hNotUnbox hcIn hcTag hFs hTy =>
      rename_i mn madt c tag fields
      rcases evalAtoms_type_sound hEnv hFs with ⟨vals, hEv, hVs⟩
      simp only [evalExpr, hEv, hFind]
      cases hRepr : madt.repr with
      | unboxedWrapper inner => exact absurd hRepr (hNotUnbox inner)
      | fieldlessEnum =>
        simp only [stepHasTy_ok]; unfold ValHasTy; rw [hTy]
        exact .ctorRegistered _ _ _ _ vals hFind hNotUnbox hcIn hcTag hVs
      | unboxedTagged =>
        simp only [stepHasTy_ok]; unfold ValHasTy; rw [hTy]
        exact .ctorRegistered _ _ _ _ vals hFind hNotUnbox hcIn hcTag hVs
    | @makeCtorUnboxed _ _ mn madt _ inner tag a _ hFind hRepr _ _ hA hTy =>
      rcases evalAtom_type_sound hEnv hA with ⟨v, hvEv, hvTy⟩
      have hAs : evalAtoms env [a] [] = .ok [v] := by simp [evalAtoms, hvEv]
      simp only [evalExpr, hAs, hFind, hRepr, stepHasTy_ok]
      unfold ValHasTy; rw [hTy]
      exact .ctorUnboxed _ _ _ v hFind hRepr hvTy
    | ctorTag hT =>
      rename_i target mn
      rcases evalAtom_type_sound hEnv hT with ⟨tv, htvEv, htvTy⟩
      simp only [evalExpr]
      cases hFind : prog.adts.find? (fun a => a.monoName == mn) with
      | none =>
        unfold ValHasTy at htvTy; simp only [stripBorrows] at htvTy
        cases htvTy with
        | ctorRegistered _ _ _ _ _ hF => rw [hFind] at hF; cases hF
        | ctorUnboxed _ _ _ _ hF => rw [hFind] at hF; cases hF
        | ctorBuiltin _ tag fs _ =>
          simp only [htvEv]; apply stepHasTy_withIds.mpr; exact resultHasTy_liftCheckedI64 rfl
      | some madt =>
        rcases madt with ⟨mName, mCtors, mRepr, mBase⟩
        cases mRepr with
        | unboxedWrapper inner =>
          simp only [htvEv, stepHasTy_ok]; exact ValHasTyCore.int 0 (by decide)
        | fieldlessEnum | unboxedTagged =>
          unfold ValHasTy at htvTy; simp only [stripBorrows] at htvTy
          cases htvTy with
          | ctorRegistered _ _ _ tag _ _ =>
            simp only [htvEv]; apply stepHasTy_withIds.mpr; exact resultHasTy_liftCheckedI64 rfl
          | ctorBuiltin _ _ _ hF => rw [hFind] at hF; cases hF
          | ctorUnboxed _ _ _ _ hF hR =>
            rw [hFind] at hF; injection hF with hm; subst hm; cases hR
    | ctorProjUnboxed hT hFind hRepr hEq =>
      rename_i target mn madt inner tag
      rcases madt with ⟨mName, mCtors, mRepr, mBase⟩
      dsimp only at hRepr; subst hRepr
      rcases evalAtom_type_sound hEnv hT with ⟨tv, htvEv, htvTy⟩
      simp only [evalExpr, hFind, htvEv, EvalResult.withIds, stepHasTy_ok]
      unfold ValHasTy at htvTy ⊢; simp only [stripBorrows] at htvTy
      cases htvTy with
      | ctorRegistered _ _ _ _ _ hF hNU =>
        rw [hFind] at hF; injection hF with hm; subst hm; exact absurd rfl (hNU inner)
      | ctorBuiltin _ _ _ hF => rw [hFind] at hF; cases hF
      | ctorUnboxed _ _ inner' _ hF hR hvInner =>
        rw [hFind] at hF; injection hF with hm; subst hm
        injection hR with hi; subst hi
        rw [← hEq]; exact hvInner
    | ctorProjBoxed hT hTagOrSingle hFind hNotUnbox hFieldTy =>
      rename_i x xTy mn madt tag idx
      rcases madt with ⟨mName, mCtors, mRepr, mBase⟩
      rcases evalAtom_type_sound hEnv hT with ⟨tv, htvEv, htvTy⟩
      unfold ValHasTy at htvTy; simp only [stripBorrows] at htvTy
      cases htvTy with
      | ctorBuiltin _ _ _ hF => rw [hFind] at hF; cases hF
      | ctorUnboxed _ _ _ _ hF hR =>
        rw [hFind] at hF; injection hF with hm; subst hm; exact absurd hR (hNotUnbox _)
      | ctorRegistered _ madt' c cTag fs hF _ hcIn hcTag hFs =>
        rw [hFind] at hF; injection hF with hm; subst hm
        have hTagEq : c.tag = tag := by
          rcases hTagOrSingle with hKnown | ⟨hLen1, c0, hc0In, hc0Tag⟩
          · rcases hTags.1 x mn tag hKnown with ⟨fs0, hLookX⟩
            simp only [evalAtom, hLookX] at htvEv
            injection htvEv with hEqV
            injection hEqV with _ hTgEq _
            exact hcTag.trans hTgEq.symm
          · cases hCs : mCtors with
            | nil => simp [hCs] at hLen1
            | cons c1 rest =>
              cases rest with
              | cons _ _ => simp [hCs] at hLen1
              | nil =>
                simp only [hCs, List.mem_singleton] at hcIn hc0In
                subst hcIn; subst hc0In; exact hc0Tag
        rcases hFieldTy c hcIn hTagEq with ⟨fty, hFtyGet, hFtyEq⟩
        rcases listValHasTy_getElem hFs hFtyGet with ⟨fv, hfvGet, hfvTy⟩
        simp only [evalExpr, hFind]
        cases mRepr with
        | unboxedWrapper inner => exact absurd rfl (hNotUnbox inner)
        | fieldlessEnum | unboxedTagged =>
          simp only [htvEv, hfvGet, stepHasTy_ok]
          unfold ValHasTy at hfvTy ⊢; rw [← hFtyEq]; exact hfvTy
    | makeArray hElems =>
      rcases evalAtoms_array_sound hEnv hElems with ⟨vs, hEv, hVs⟩
      simp only [evalExpr, hEv, stepHasTy_ok]
      exact ValHasTyCore.array vs _ hVs
    | arraySet hArr hIdx hVal =>
      rcases evalAtom_type_sound hEnv hArr with ⟨av, havEv, havTy⟩
      rcases evalAtom_type_sound hEnv hIdx with ⟨iv, hivEv, hivTy⟩
      rcases evalAtom_type_sound hEnv hVal with ⟨nv, hnvEv, hnvTy⟩
      unfold ValHasTy at havTy hivTy; simp only [stripBorrows] at havTy hivTy
      cases havTy with
      | array es _ hElems =>
        cases hivTy with
        | int i _ =>
          simp only [evalExpr, havEv, hivEv]; split
          · trivial
          · simp only [hnvEv, stepHasTy_ok]
            apply ValHasTyCore.array
            intro u hu
            rcases mem_set_or hu with rfl | hm
            · exact hnvTy
            · exact hElems u hm
    | arraySwap hArr hI hJ =>
      rcases evalAtom_type_sound hEnv hArr with ⟨av, havEv, havTy⟩
      rcases evalAtom_type_sound hEnv hI with ⟨iv, hivEv, hivTy⟩
      rcases evalAtom_type_sound hEnv hJ with ⟨jv, hjvEv, hjvTy⟩
      unfold ValHasTy at havTy hivTy hjvTy; simp only [stripBorrows] at havTy hivTy hjvTy
      cases havTy with
      | array es _ hElems =>
        cases hivTy with
        | int i _ =>
          cases hjvTy with
          | int j _ =>
            simp only [evalExpr, havEv, hivEv, hjvEv]; split
            · trivial
            · cases hgi : es[i.toNat]? with
              | none => trivial
              | some vi =>
                cases hgj : es[j.toNat]? with
                | none => trivial
                | some vj =>
                  simp only [stepHasTy_ok]
                  apply ValHasTyCore.array
                  intro u hu
                  rcases mem_set_or hu with rfl | hm1
                  · exact hElems _ (List.mem_of_getElem? hgi)
                  · rcases mem_set_or hm1 with rfl | hm2
                    · exact hElems _ (List.mem_of_getElem? hgj)
                    · exact hElems u hm2
    | borrowVal hT | takeOwned hT | cloneVal hT =>
      rcases evalAtom_type_sound hEnv hT with ⟨v, hvEv, hvTy⟩
      simp only [evalExpr, hvEv, EvalResult.withIds, stepHasTy_ok]; exact hvTy
    | dropVal | freeShallow =>
      exact ValHasTyCore.unit
    | letVal hRhs hBody =>
      rename_i name tyRhs rhs body
      simp only [evalExpr]
      have hR := ih ids Γ tctx env rhs tyRhs hEnv hTags hRhs
      cases hEv : evalExpr b' prog ids env rhs with
      | ok next v =>
        simp only [hEv, stepHasTy_ok] at hR
        exact ih next ((name, tyRhs) :: Γ) (tctx.killVar name) ((name, v) :: env) body ty
          (envHasTy_cons hEnv hR) (envMatchesTagCtx_cons_kill hTags name v) hBody
      | trap _ | outOfSteps => trivial
      | internalError _ => simp [hEv] at hR
    | letCtorTag hX hNe hBody =>
      rename_i name x xTy mn body
      simp only [evalExpr]
      have hTagExpr : PureExprHasTy prog Γ tctx (.ctorTag (.var x xTy) mn) .int := .ctorTag hX
      have hR := ih ids Γ tctx env (.ctorTag (.var x xTy) mn) .int hEnv hTags hTagExpr
      cases hEv : evalExpr b' prog ids env (.ctorTag (.var x xTy) mn) with
      | ok next v =>
        simp only [hEv, stepHasTy_ok] at hR
        have hTags' : EnvMatchesTagCtx prog ((name, v) :: env)
            { (tctx.killVar name) with tagVars := (name, x, mn) :: (tctx.killVar name).tagVars } := by
          have hKill := envMatchesTagCtx_cons_kill hTags name v
          refine ⟨hKill.1, ?_⟩
          intro tv x' mn' htv k hk hge hNotUnbox
          cases htv with
          | tail _ ht => exact hKill.2 tv x' mn' ht k hk hge hNotUnbox
          | head =>
            simp only [lookupVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
            subst hk
            have hXNe : (name == x) = false := beq_false_of_ne hNe
            simp only [lookupVal, hXNe, Bool.false_eq_true, ↓reduceIte]
            cases b' with
            | zero => simp [evalExpr] at hEv
            | succ b'' =>
              simp only [evalExpr] at hEv
              cases hFind : prog.adts.find? (fun a => a.monoName == mn) with
              | none =>
                simp only [hFind, evalAtom] at hEv
                cases hLx : lookupVal x env with
                | none => simp [hLx, EvalResult.withIds] at hEv
                | some xv =>
                  simp only [hLx] at hEv
                  cases xv with
                  | ctor mn0 tg0 fs0 =>
                    have hkEq := (liftIntResult_checkedI64_ok (withIds_ok hEv)).1
                    subst hkEq
                    rcases evalAtom_type_sound hEnv hX with ⟨tv0, htv0Ev, htv0Ty⟩
                    simp only [evalAtom, hLx, EvalResult.ok.injEq] at htv0Ev
                    subst htv0Ev
                    unfold ValHasTy at htv0Ty; simp only [stripBorrows] at htv0Ty
                    cases htv0Ty with
                    | ctorRegistered _ _ _ _ _ hF => rw [hFind] at hF; cases hF
                    | ctorUnboxed _ _ _ _ hF => rw [hFind] at hF; cases hF
                    | ctorBuiltin _ _ _ _ => exact ⟨fs0, by simp⟩
                  | _ => simp at hEv
              | some madt =>
                rcases madt with ⟨mName, mCtors, mRepr, mBase⟩
                simp only [hFind] at hEv
                cases mRepr with
                | unboxedWrapper inner => exact absurd rfl (hNotUnbox _ hFind inner)
                | fieldlessEnum | unboxedTagged =>
                  simp only [evalAtom] at hEv
                  cases hLx : lookupVal x env with
                  | none => simp [hLx, EvalResult.withIds] at hEv
                  | some xv =>
                    simp only [hLx] at hEv
                    cases xv with
                    | ctor mn0 tg0 fs0 =>
                      have hkEq := (liftIntResult_checkedI64_ok (withIds_ok hEv)).1
                      subst hkEq
                      rcases evalAtom_type_sound hEnv hX with ⟨tv0, htv0Ev, htv0Ty⟩
                      simp only [evalAtom, hLx, EvalResult.ok.injEq] at htv0Ev
                      subst htv0Ev
                      unfold ValHasTy at htv0Ty; simp only [stripBorrows] at htv0Ty
                      cases htv0Ty with
                      | ctorBuiltin _ _ _ hF => rw [hFind] at hF; cases hF
                      | ctorUnboxed _ _ _ _ hF hR0 =>
                        rw [hFind] at hF; injection hF with hm; subst hm; cases hR0
                      | ctorRegistered _ _ _ _ _ _ _ _ _ _ => exact ⟨fs0, by simp⟩
                    | _ => simp at hEv
        exact ih next ((name, .int) :: Γ) _ ((name, v) :: env) body ty
          (envHasTy_cons hEnv hR) hTags' hBody
      | trap _ | outOfSteps => trivial
      | internalError _ => simp [hEv] at hR
    | caseBool hS hT hF =>
      rcases evalAtom_type_sound hEnv hS with ⟨sv, hsvEv, hsvTy⟩
      unfold ValHasTy at hsvTy; simp only [stripBorrows] at hsvTy
      cases hsvTy with
      | bool b =>
        simp only [evalExpr, hsvEv]
        cases b
        · exact ih ids Γ tctx env _ _ hEnv hTags hF
        · exact ih ids Γ tctx env _ _ hEnv hTags hT
    | caseInt hS hBrs hDef =>
      rename_i scrut branches defBr
      rcases evalAtom_type_sound hEnv hS with ⟨sv, hsvEv, hsvTy⟩
      unfold ValHasTy at hsvTy; simp only [stripBorrows] at hsvTy
      cases hsvTy with
      | int n =>
        simp only [evalExpr, hsvEv]
        cases hf : findIntBranch n branches with
        | none => exact ih ids Γ tctx env defBr ty hEnv hTags hDef
        | some br =>
          have hRefTags : EnvMatchesTagCtx prog env (tctx.refineBranch prog scrut n) := by
            unfold TagCtx.refineBranch
            cases scrut with
            | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => exact hTags
            | var tv tvTy =>
              dsimp only
              split
              · rename_i hNonNeg
                refine ⟨?_, hTags.2⟩
                intro x mn tag hx
                rcases List.mem_append.mp hx with hAdd | hOld
                · rcases List.mem_filterMap.mp hAdd with ⟨⟨tv', x', mn'⟩, hMemTV, hFM⟩
                  dsimp only at hFM
                  split at hFM
                  · rename_i hTvEq
                    have hEqTv : tv' = tv := beq_iff_eq.mp hTvEq
                    subst hEqTv
                    have hLookTv : lookupVal tv' env = some (.int n) := by
                      cases hLk : lookupVal tv' env with
                      | none => simp [evalAtom, hLk] at hsvEv
                      | some v =>
                        simp only [evalAtom, hLk, EvalResult.ok.injEq] at hsvEv
                        subst hsvEv; rfl
                    cases hFind : prog.adts.find? (fun a => a.monoName == mn') with
                    | none =>
                      simp only [hFind, Option.some.injEq, Prod.mk.injEq] at hFM
                      rcases hFM with ⟨rfl, rfl, rfl⟩
                      exact hTags.2 tv' x' mn' hMemTV n hLookTv hNonNeg (fun _ hF => by rw [hFind] at hF; cases hF)
                    | some madt =>
                      rcases madt with ⟨mName, mCtors, mRepr, mBase⟩
                      simp only [hFind] at hFM
                      cases mRepr with
                      | unboxedWrapper inner => simp at hFM
                      | fieldlessEnum | unboxedTagged =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at hFM
                        rcases hFM with ⟨rfl, rfl, rfl⟩
                        exact hTags.2 tv' x' mn' hMemTV n hLookTv hNonNeg
                          (fun madt' hF inner hRU => by
                            rw [hFind] at hF; injection hF with hm; subst hm; cases hRU)
                  · cases hFM
                · exact hTags.1 x mn tag hOld
              · exact hTags
          exact ih ids Γ (tctx.refineBranch prog scrut n) env br ty hEnv hRefTags
            (hBrs n br (findIntBranch_mem hf))
    | trap => trivial

/-- **Top-Level Core IR Type Soundness (`evalMain_type_sound`):**
    Any pure well-typed `CoreProgram` whose zero-arg `main` has return type `retTy`
    NEVER returns `.internalError` from `evalMain`, and any `.ok v` satisfies `ValHasTy prog v retTy`. -/
theorem evalMain_type_sound (prog : CoreProgram) (hProg : PureProgWellTyped prog)
    (mainFn : CoreFn) (hMain : lookupFn "main" prog.functions = some mainFn)
    (hNoParams : mainFn.params = []) (budget : Nat) :
    ResultHasTy prog (evalMain prog budget) mainFn.retTy := by
  unfold evalMain
  simp only [hMain, hNoParams, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hBody := hProg.1 mainFn (lookupFn_mem hMain)
  rw [hNoParams] at hBody
  exact evalExpr_type_sound prog hProg budget {} [] TagCtx.empty [] mainFn.body mainFn.retTy
    (envHasTy_nil prog) (envMatchesTagCtx_empty prog []) hBody

/-- **Non-Vacuity Witness for `PureProgWellTyped`:**
    Proves that a realistic `CoreProgram` containing a single-constructor boxed ADT
    (`Pair Int Int`, destructured directly without a dead `ctorTag`+`caseInt`!) AND an
    unboxed wrapper ADT (`NodeId Int`) satisfies `PureProgWellTyped`! -/
theorem pureProgWellTyped_non_vacuity_witness :
    let pairAdt : MonoAdt :=
      { monoName := "Pair", baseName := "Pair"
      , ctors := [{ name := "Pair", tag := 0, fields := [.int, .int] }]
      , repr := .unboxedTagged }
    let nodeIdAdt : MonoAdt :=
      { monoName := "NodeId", baseName := "NodeId"
      , ctors := [{ name := "NodeId", tag := 0, fields := [.int] }]
      , repr := .unboxedWrapper .int }
    let mainBody : CoreExpr :=
      .letVal "p" (.adt "Pair") (.makeCtor "Pair" 0 [.intLit 10, .intLit 32] (.adt "Pair"))
        (.letVal "a" .int (.ctorProj (.var "p" (.adt "Pair")) "Pair" 0 0 .int)
          (.letVal "n" (.adt "NodeId") (.makeCtor "NodeId" 0 [.var "a" .int] (.adt "NodeId"))
            (.letVal "u" .int (.ctorProj (.var "n" (.adt "NodeId")) "NodeId" 0 0 .int)
              (.letVal "_d" .unit (.dropVal (.var "p" (.adt "Pair")) (.adt "Pair"))
                (.atom (.var "u" .int))))))
    let prog : CoreProgram :=
      { layer := .core, moduleName := "Witness", exports := ["main"]
      , adts := [pairAdt, nodeIdAdt], records := [], foreigns := []
      , functions := [{ name := "main", params := [], retTy := .int, body := mainBody }]
      , closures := [] }
    PureProgWellTyped prog := by
  intro pairAdt nodeIdAdt mainBody prog
  refine ⟨?_, ?_⟩
  · intro fn hMem
    simp only [prog, List.mem_singleton] at hMem
    subst hMem
    refine .letVal
      (.makeCtorRegistered (madt := pairAdt) (c := { name := "Pair", tag := 0, fields := [.int, .int] })
        rfl (by intro _ h; cases h) (List.Mem.head _) rfl
        (.cons ⟨rfl, by decide⟩ (.cons ⟨rfl, by decide⟩ .nil)) rfl) ?_
    refine .letVal
      (.ctorProjBoxed (madt := pairAdt)
        ⟨.adt "Pair", rfl, rfl⟩
        (Or.inr ⟨rfl, _, List.Mem.head _, rfl⟩)
        rfl (by intro _ h; cases h)
        (by intro c hc _; simp [pairAdt] at hc; subst hc; exact ⟨.int, rfl, rfl⟩)) ?_
    refine .letVal
      (.makeCtorUnboxed (madt := nodeIdAdt) (c := { name := "NodeId", tag := 0, fields := [.int] })
        rfl rfl (List.Mem.head _) rfl
        ⟨.int, rfl, rfl⟩ rfl) ?_
    refine .letVal
      (.ctorProjUnboxed (madt := nodeIdAdt)
        ⟨.adt "NodeId", rfl, rfl⟩ rfl rfl rfl) ?_
    refine .letVal
      (.dropVal (targTy := .adt "Pair") ⟨.adt "Pair", rfl, rfl⟩) ?_
    exact .atom ⟨.int, rfl, rfl⟩
  · intro clo hMem; cases hMem

/-! ### Stage 4–7 Data-Structure Invariants: `SlotMap`, `CompactSlotMap`, `SecondaryMap`, & `StrSlice` -/

def countLiveSlots (slots : List (Int × Option Val)) : Nat :=
  (slots.filter (fun p => p.2.isSome)).length

def SlotMapLiveInv (slots : List (Int × Option Val)) (freeList : List Nat) (liveLen : Nat) : Prop :=
  liveLen = countLiveSlots slots ∧
  (∀ r ∈ freeList, ∃ g, slots[r]? = some (g, none)) ∧
  freeList.Nodup

private theorem countLiveSlots_set_none_to_some {slots : List (Int × Option Val)} {idx : Nat}
    {g g' : Int} {v : Val} (hGet : slots[idx]? = some (g, none)) :
    countLiveSlots (slots.set idx (g', some v)) = countLiveSlots slots + 1 := by
  induction slots generalizing idx with
  | nil => simp at hGet
  | cons hd rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp [countLiveSlots]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hGet
      have hi := ih hGet
      simp only [List.set_cons_succ, countLiveSlots, List.filter_cons] at hi ⊢
      cases hd.2 <;> simp_all [countLiveSlots]

private theorem countLiveSlots_set_some_to_none {slots : List (Int × Option Val)} {idx : Nat}
    {g g' : Int} {v : Val} (hGet : slots[idx]? = some (g, some v)) :
    countLiveSlots (slots.set idx (g', none)) = countLiveSlots slots - 1 := by
  induction slots generalizing idx with
  | nil => simp at hGet
  | cons hd rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp [countLiveSlots]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hGet
      have hi := ih hGet
      have hPos : 0 < countLiveSlots rest := by
        have hMem : (g, some v) ∈ rest := List.mem_of_getElem? hGet
        have hInF : (g, some v) ∈ rest.filter (fun p => p.2.isSome) :=
          List.mem_filter.mpr ⟨hMem, rfl⟩
        exact List.length_pos_of_mem hInF
      rcases hd with ⟨g0, o0⟩
      simp only [List.set_cons_succ, countLiveSlots, List.filter_cons] at hi hPos ⊢
      cases o0 with
      | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; exact hi
      | some _ => simp only [Option.isSome_some, ↓reduceIte, List.length_cons]; omega

private theorem countLiveSlots_set_some_to_some {slots : List (Int × Option Val)} {idx : Nat}
    {g g' : Int} {v v' : Val} (hGet : slots[idx]? = some (g, some v)) :
    countLiveSlots (slots.set idx (g', some v')) = countLiveSlots slots := by
  induction slots generalizing idx with
  | nil => simp at hGet
  | cons hd rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp [countLiveSlots]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hGet
      have hi := ih hGet
      simp only [List.set_cons_succ, countLiveSlots, List.filter_cons] at hi ⊢
      cases hd.2 <;> simp_all [countLiveSlots]

private theorem countLiveSlots_append_some (slots : List (Int × Option Val)) (g : Int) (v : Val) :
    countLiveSlots (slots ++ [(g, some v)]) = countLiveSlots slots + 1 := by
  simp [countLiveSlots, List.filter_append]

private theorem countLiveSlots_append_replicate_none (slots : List (Int × Option Val)) (k : Nat) (g : Int) :
    countLiveSlots (slots ++ List.replicate k (g, none)) = countLiveSlots slots := by
  have hNil : (List.replicate k (g, (none : Option Val))).filter (fun p => p.2.isSome) = [] := by
    induction k with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp [countLiveSlots, List.filter_append, hNil]

private theorem countLiveSlots_map_none (slots : List (Int × Option Val)) :
    countLiveSlots (slots.map (fun (g, _) => (g, none))) = 0 := by
  induction slots with
  | nil => rfl
  | cons hd rest ih => simpa [countLiveSlots] using ih

theorem slotMapNew_liveInv (ids : ContainerIds) (e : Ty) :
    evalUnary .slotMapNew .unit (.slotMap e) ids = .ok (.slotMap ids.slot [] [] 0) ∧
    SlotMapLiveInv [] [] 0 :=
  ⟨rfl, rfl, (fun _ h => by cases h), List.nodup_nil⟩

theorem slotMapInsert_liveInv {uid uid' : Int} {slots slots' : List (Int × Option Val)}
    {freeList free' : List Nat} {liveLen liveLen' : Nat} {v idVal : Val}
    (hInv : SlotMapLiveInv slots freeList liveLen)
    (hEq : evalBinary .slotMapInsert (.slotMap uid slots freeList liveLen) v =
      .ok (.tuple [.slotMap uid' slots' free' liveLen', idVal])) :
    SlotMapLiveInv slots' free' liveLen' := by
  rcases hInv with ⟨hLen, hFree, hNd⟩
  unfold evalBinary at hEq
  cases freeList with
  | nil =>
    dsimp only at hEq
    split at hEq
    · cases hEq
    · cases hChk : checkedI64 (Int.ofNat slots.length) with
      | trap _ => rw [hChk] at hEq; cases hEq
      | ok idx64 =>
        rw [hChk] at hEq
        simp only [EvalResult.ok.injEq, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
        rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
        refine ⟨?_, (fun _ h => by cases h), List.nodup_nil⟩
        rw [countLiveSlots_append_some, hLen]
  | cons reuseIdx restFree =>
    dsimp only at hEq
    cases hGet : slots[reuseIdx]? with
    | none => simp [hGet] at hEq
    | some p =>
      rcases p with ⟨gen, ov⟩
      cases ov with
      | some _ => simp [hGet] at hEq
      | none =>
        simp only [hGet] at hEq
        cases hChk : checkedI64 (Int.ofNat reuseIdx) with
        | trap _ => rw [hChk] at hEq; cases hEq
        | ok idx64 =>
          rw [hChk] at hEq
          simp only [EvalResult.ok.injEq, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
          rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
          have hNdParts := List.nodup_cons.mp hNd
          refine ⟨?_, ?_, hNdParts.2⟩
          · rw [countLiveSlots_set_none_to_some hGet, hLen]
          · intro r hr
            have hNe : r ≠ reuseIdx := fun heq => hNdParts.1 (heq ▸ hr)
            rcases hFree r (List.Mem.tail _ hr) with ⟨g, hgr⟩
            exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩

theorem slotMapSet_liveInv {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid uid' idUid idx gen : Int} {slots slots' : List (Int × Option Val)}
    {freeList free' : List Nat} {liveLen liveLen' : Nat} {v : Val} {okFlag : Bool} {retTy : Ty}
    (hInv : SlotMapLiveInv slots freeList liveLen)
    (hEq : evalPrimCall prog step ids .slotMapSet
      [.slotMap uid slots freeList liveLen, .slotId idUid idx gen, v] retTy =
      .ok ids (.tuple [.slotMap uid' slots' free' liveLen', .bool okFlag])) :
    SlotMapLiveInv slots' free' liveLen' := by
  rcases hInv with ⟨hLen, hFree, hNd⟩
  unfold evalPrimCall at hEq
  dsimp only at hEq
  split at hEq
  · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
    rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
    exact ⟨hLen, hFree, hNd⟩
  · cases hGet : slots[idx.toNat]? with
    | none =>
      simp only [hGet, StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
      rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
      exact ⟨hLen, hFree, hNd⟩
    | some p =>
      rcases p with ⟨slotGen, ov⟩
      cases ov with
      | none =>
        simp only [hGet, StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
        rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
        exact ⟨hLen, hFree, hNd⟩
      | some oldV =>
        simp only [hGet] at hEq
        split at hEq
        · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
          rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
          refine ⟨by rw [countLiveSlots_set_some_to_some hGet, hLen], ?_, hNd⟩
          intro r hr
          rcases hFree r hr with ⟨g, hgr⟩
          have hNe : r ≠ idx.toNat := by intro heq; subst heq; rw [hGet] at hgr; cases hgr
          exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
        · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
          rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
          exact ⟨hLen, hFree, hNd⟩

theorem slotMapRemove_liveInv {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid uid' idUid idx gen : Int} {slots slots' : List (Int × Option Val)}
    {freeList free' : List Nat} {liveLen liveLen' : Nat} {resVal : Val} {tSm : Ty} {mn : String}
    (hInv : SlotMapLiveInv slots freeList liveLen)
    (hEq : evalPrimCall prog step ids .slotMapRemove
      [.slotMap uid slots freeList liveLen, .slotId idUid idx gen] (.tuple [tSm, .adt mn]) =
      .ok ids (.tuple [.slotMap uid' slots' free' liveLen', resVal])) :
    SlotMapLiveInv slots' free' liveLen' := by
  rcases hInv with ⟨hLen, hFree, hNd⟩
  unfold evalPrimCall at hEq
  dsimp only at hEq
  split at hEq
  · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
    rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
    exact ⟨hLen, hFree, hNd⟩
  · cases hGet : slots[idx.toNat]? with
    | none =>
      simp only [hGet, StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
      rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
      exact ⟨hLen, hFree, hNd⟩
    | some p =>
      rcases p with ⟨slotGen, ov⟩
      cases ov with
      | none =>
        simp only [hGet, StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
        rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
        exact ⟨hLen, hFree, hNd⟩
      | some v =>
        have hIdxLt : idx.toNat < slots.length :=
          Decidable.byContradiction fun hGe => by
            have hNone : slots[idx.toNat]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
            rw [hNone] at hGet; cases hGet
        have hNotInFree : idx.toNat ∉ freeList := by
          intro hMem; rcases hFree _ hMem with ⟨g, hgr⟩; rw [hGet] at hgr; cases hgr
        simp only [hGet] at hEq
        split at hEq
        · split at hEq
          · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
            rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
            refine ⟨by rw [countLiveSlots_set_some_to_none hGet, hLen], ?_, hNd⟩
            intro r hr
            rcases hFree r hr with ⟨g, hgr⟩
            have hNe : r ≠ idx.toNat := fun heq => hNotInFree (heq ▸ hr)
            exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
          · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
            rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
            refine ⟨by rw [countLiveSlots_set_some_to_none hGet, hLen], ?_, nodup_append_singleton hNd hNotInFree⟩
            intro r hr
            rcases List.mem_append.mp hr with hOld | hNew
            · rcases hFree r hOld with ⟨g, hgr⟩
              have hNe : r ≠ idx.toNat := fun heq => hNotInFree (heq ▸ hOld)
              exact ⟨g, by rw [List.getElem?_set_ne hNe.symm]; exact hgr⟩
            · rw [List.mem_singleton] at hNew; subst hNew
              exact ⟨slotGen + 1, List.getElem?_set_self hIdxLt⟩
        · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.slotMap.injEq] at hEq
          rcases hEq with ⟨⟨_, rfl, rfl, rfl⟩, _⟩
          exact ⟨hLen, hFree, hNd⟩

/-- **Stale-Handle Rejection After Remove (`SlotMap`):**
    Immediately after removing a live handle `(uid, idx, gen)`, calling `SlotMap.get` with the
    removed handle deterministically returns `Nothing` (tag 0). -/
theorem slotMapRemove_then_get_nothing {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid idx gen : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {sm' v : Val} {tSm : Ty} {mn : String}
    (hRem : evalPrimCall prog step ids .slotMapRemove
      [.slotMap uid slots freeList liveLen, .slotId uid idx gen] (.tuple [tSm, .adt mn]) =
      .ok ids (.tuple [sm', .ctor mn 1 [v]])) :
    evalPrimCall prog step ids .slotMapGet [sm', .slotId uid idx gen] (.adt mn) = .ok ids (.ctor mn 0 []) := by
  unfold evalPrimCall at hRem
  dsimp only at hRem
  split at hRem
  · cases hRem
  · cases hGet : slots[idx.toNat]? with
    | none => simp [hGet] at hRem
    | some p =>
      rcases p with ⟨slotGen, ov⟩
      cases ov with
      | none => simp [hGet] at hRem
      | some w =>
        have hIdxLt : idx.toNat < slots.length :=
          Decidable.byContradiction fun hGe => by
            have hNone : slots[idx.toNat]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
            rw [hNone] at hGet; cases hGet
        simp only [hGet] at hRem
        split at hRem
        · split at hRem
          · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq] at hRem
            rcases hRem with ⟨rfl, _⟩
            unfold evalPrimCall; dsimp only
            simp [List.getElem?_set_self hIdxLt]
          · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq] at hRem
            rcases hRem with ⟨rfl, _⟩
            unfold evalPrimCall; dsimp only
            simp [List.getElem?_set_self hIdxLt]
        · cases hRem

/-! ### `Arena.next`: looping visits every item once -/

/-- **`Arena.next` returns the item right after `prev`** (the first one without `prev`), and `Arena.get`
    on the returned ID succeeds. -/
theorem arenaNext_item {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid : Int} {es : List Val} {pn mn : String} {tag : Nat} {prev : List Val} {start : Nat} {id : Val}
    (hStart : (prev = [] ∧ start = 0) ∨ ∃ idx, prev = [.arenaId uid idx] ∧ start = idx.toNat + 1)
    (hNext : evalPrimCall prog step ids .arenaNext [.arena uid es, .ctor pn tag prev] (.adt mn) = .ok ids (.ctor mn 1 [id])) :
    ∃ v, id = .arenaId uid (Int.ofNat start) ∧ es[start]? = some v ∧
      evalBinary .arenaGet (.arena uid es) id = .ok v := by
  have hId : start < es.length ∧ id = .arenaId uid (Int.ofNat start) := by
    rcases hStart with ⟨rfl, rfl⟩ | ⟨idx, rfl, rfl⟩ <;>
    · simp only [evalPrimCall, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hNext
      split at hNext
      · rename_i j hj
        simp only [Option.filter_eq_some_iff, Option.some.injEq, decide_eq_true_eq] at hj
        simp only [StepResult.ok.injEq, true_and, Val.ctor.injEq, List.cons.injEq, and_true, true_and] at hNext
        rcases hj with ⟨rfl, hLt⟩
        exact ⟨hLt, hNext.symm⟩
      · simp at hNext
  rcases hId with ⟨hLt, rfl⟩
  refine ⟨es[start], rfl, List.getElem?_eq_getElem hLt, ?_⟩
  simp [evalBinary, hLt]

/-- **`Arena.next` ends only after the last item:** `Nothing` means there is no item at or after the start. -/
theorem arenaNext_done {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid : Int} {es : List Val} {pn mn : String} {tag : Nat} {prev : List Val} {start : Nat}
    (hStart : (prev = [] ∧ start = 0) ∨ ∃ idx, prev = [.arenaId uid idx] ∧ start = idx.toNat + 1)
    (hNext : evalPrimCall prog step ids .arenaNext [.arena uid es, .ctor pn tag prev] (.adt mn) = .ok ids (.ctor mn 0 [])) :
    es.length ≤ start := by
  rcases hStart with ⟨rfl, rfl⟩ | ⟨idx, rfl, rfl⟩ <;>
  · simp only [evalPrimCall, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hNext
    split at hNext
    · simp at hNext
    · rename_i hNone
      simpa [Option.filter_eq_none_iff] using hNone

/-! ### `SlotMap.next`: looping visits every live slot once -/

/-- `nextLiveSlot` finds the first live slot of a list whose head has index `i`, and skips none. -/
theorem nextLiveSlot_some {slots : List (Int × Option Val)} {i j : Nat} {gen : Int}
    (h : nextLiveSlot slots i = some (j, gen)) :
    ∃ k v, j = i + k ∧ slots[k]? = some (gen, some v) ∧
      ∀ m, m < k → ∀ g w, slots[m]? ≠ some (g, some w) := by
  induction slots generalizing i with
  | nil => simp [nextLiveSlot] at h
  | cons s rest ih =>
    rcases s with ⟨g0, v0⟩
    cases v0 with
    | some v =>
      simp only [nextLiveSlot, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨0, v, rfl, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | none =>
      simp only [nextLiveSlot] at h
      rcases ih h with ⟨k, v, hj, hk, hskip⟩
      refine ⟨k + 1, v, by omega, by simpa using hk, ?_⟩
      intro m hm g w
      cases m with
      | zero => simp
      | succ m' => simpa using hskip m' (by omega) g w

theorem nextLiveSlot_none {slots : List (Int × Option Val)} {i : Nat}
    (h : nextLiveSlot slots i = none) : ∀ (m : Nat) (g : Int) (w : Val), slots[m]? ≠ some (g, some w) := by
  induction slots generalizing i with
  | nil => simp
  | cons s rest ih =>
    rcases s with ⟨g0, v0⟩
    cases v0 with
    | some v => simp [nextLiveSlot] at h
    | none =>
      simp only [nextLiveSlot] at h
      intro m g w
      cases m with
      | zero => simp
      | succ m' => simpa using ih h m' g w

/-- **`SlotMap.next` returns a live ID and skips nothing.** After position `prev` (or from the start),
    the returned index is the first live one, and `SlotMap.get` on the returned ID succeeds. -/
theorem slotMapNext_live {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {pn mn mg : String} {tag : Nat} {prev : List Val} {start : Nat} {id : Val}
    (hStart : (prev = [] ∧ start = 0) ∨ ∃ idx gen, prev = [.slotId uid idx gen] ∧ start = idx.toNat + 1)
    (hNext : evalPrimCall prog step ids .slotMapNext
      [.slotMap uid slots freeList liveLen, .ctor pn tag prev] (.adt mn) = .ok ids (.ctor mn 1 [id])) :
    ∃ j gen v, id = .slotId uid (Int.ofNat j) gen ∧ start ≤ j ∧ slots[j]? = some (gen, some v) ∧
      (∀ m, start ≤ m → m < j → ∀ g w, slots[m]? ≠ some (g, some w)) ∧
      evalPrimCall prog step ids .slotMapGet [.slotMap uid slots freeList liveLen, id] (.adt mg) =
        .ok ids (.ctor mg 1 [v]) := by
  have hScan : ∃ j gen, nextLiveSlot (slots.drop start) start = some (j, gen) ∧
      id = .slotId uid (Int.ofNat j) gen := by
    rcases hStart with ⟨rfl, rfl⟩ | ⟨idx, g, rfl, rfl⟩ <;>
    · simp only [evalPrimCall, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hNext
      split at hNext
      · rename_i j gen hj
        simp only [StepResult.ok.injEq, true_and, Val.ctor.injEq, List.cons.injEq, and_true, true_and] at hNext
        exact ⟨j, gen, hj, hNext.symm⟩
      · simp at hNext
  rcases hScan with ⟨j, gen, hj, rfl⟩
  rcases nextLiveSlot_some hj with ⟨k, v, rfl, hk, hskip⟩
  rw [List.getElem?_drop] at hk
  have hLt : start + k < slots.length := by
    rcases Nat.lt_or_ge (start + k) slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  refine ⟨start + k, gen, v, rfl, by omega, hk, ?_, ?_⟩
  · intro m hm1 hm2 g w
    have := hskip (m - start) (by omega) g w
    rwa [List.getElem?_drop, show start + (m - start) = m by omega] at this
  · have hNotOob : (uid != uid || decide (Int.ofNat (start + k) < 0) ||
        decide (Int.ofNat (start + k) ≥ Int.ofNat slots.length)) = false := by
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; omega⟩
    have hNat : (Int.ofNat (start + k)).toNat = start + k := rfl
    simp only [evalPrimCall, hNotOob, Bool.false_eq_true, ↓reduceIte, hNat, hk, beq_self_eq_true]

/-- **`SlotMap.next` ends only when nothing is left:** `Nothing` means no live slot at or after the start. -/
theorem slotMapNext_done {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {pn mn : String} {tag : Nat} {prev : List Val} {start : Nat}
    (hStart : (prev = [] ∧ start = 0) ∨ ∃ idx gen, prev = [.slotId uid idx gen] ∧ start = idx.toNat + 1)
    (hNext : evalPrimCall prog step ids .slotMapNext
      [.slotMap uid slots freeList liveLen, .ctor pn tag prev] (.adt mn) = .ok ids (.ctor mn 0 [])) :
    ∀ m, start ≤ m → ∀ g w, slots[m]? ≠ some (g, some w) := by
  have hScan : nextLiveSlot (slots.drop start) start = none := by
    rcases hStart with ⟨rfl, rfl⟩ | ⟨idx, g, rfl, rfl⟩ <;>
    · simp only [evalPrimCall, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hNext
      split at hNext
      · simp at hNext
      · assumption
  intro m hm g w
  have := nextLiveSlot_none hScan (m - start) g w
  rwa [List.getElem?_drop, show start + (m - start) = m by omega] at this

/-- **`CompactSlotMap.next` returns a live ID and skips nothing.** After position `prev` (or from the start),
    the returned index is the first live one, and `CompactSlotMap.get` on the returned ID succeeds. -/
theorem compactSlotMapNext_live {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {pn mn mg : String} {tag : Nat} {prev : List Val} {start : Nat} {id : Val}
    (hStart : (prev = [] ∧ start = 0) ∨ ∃ idx gen, prev = [.compactSlotId uid idx gen] ∧ start = idx.toNat + 1)
    (hNext : evalPrimCall prog step ids .compactSlotMapNext
      [.compactSlotMap uid slots freeList liveLen, .ctor pn tag prev] (.adt mn) = .ok ids (.ctor mn 1 [id])) :
    ∃ j gen v, id = .compactSlotId uid (Int.ofNat j) gen ∧ start ≤ j ∧ slots[j]? = some (gen, some v) ∧
      (∀ m, start ≤ m → m < j → ∀ g w, slots[m]? ≠ some (g, some w)) ∧
      evalPrimCall prog step ids .compactSlotMapGet [.compactSlotMap uid slots freeList liveLen, id] (.adt mg) =
        .ok ids (.ctor mg 1 [v]) := by
  have hScan : ∃ j gen, nextLiveSlot (slots.drop start) start = some (j, gen) ∧
      id = .compactSlotId uid (Int.ofNat j) gen := by
    rcases hStart with ⟨rfl, rfl⟩ | ⟨idx, g, rfl, rfl⟩ <;>
    · simp only [evalPrimCall, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hNext
      split at hNext
      · rename_i j gen hj
        simp only [StepResult.ok.injEq, true_and, Val.ctor.injEq, List.cons.injEq, and_true, true_and] at hNext
        exact ⟨j, gen, hj, hNext.symm⟩
      · simp at hNext
  rcases hScan with ⟨j, gen, hj, rfl⟩
  rcases nextLiveSlot_some hj with ⟨k, v, rfl, hk, hskip⟩
  rw [List.getElem?_drop] at hk
  have hLt : start + k < slots.length := by
    rcases Nat.lt_or_ge (start + k) slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  refine ⟨start + k, gen, v, rfl, by omega, hk, ?_, ?_⟩
  · intro m hm1 hm2 g w
    have := hskip (m - start) (by omega) g w
    rwa [List.getElem?_drop, show start + (m - start) = m by omega] at this
  · have hNotOob : (uid != uid || decide (Int.ofNat (start + k) < 0) ||
        decide (Int.ofNat (start + k) ≥ Int.ofNat slots.length)) = false := by
      simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by simp only [Int.ofNat_eq_natCast]; omega, by simp only [Int.ofNat_eq_natCast]; omega⟩
    have hNat : (Int.ofNat (start + k)).toNat = start + k := rfl
    simp only [evalPrimCall, hNotOob, Bool.false_eq_true, ↓reduceIte, hNat, hk, beq_self_eq_true]

/-- **`CompactSlotMap.next` ends only when nothing is left:** `Nothing` means no live slot at or after the start. -/
theorem compactSlotMapNext_done {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {pn mn : String} {tag : Nat} {prev : List Val} {start : Nat}
    (hStart : (prev = [] ∧ start = 0) ∨ ∃ idx gen, prev = [.compactSlotId uid idx gen] ∧ start = idx.toNat + 1)
    (hNext : evalPrimCall prog step ids .compactSlotMapNext
      [.compactSlotMap uid slots freeList liveLen, .ctor pn tag prev] (.adt mn) = .ok ids (.ctor mn 0 [])) :
    ∀ m, start ≤ m → ∀ g w, slots[m]? ≠ some (g, some w) := by
  have hScan : nextLiveSlot (slots.drop start) start = none := by
    rcases hStart with ⟨rfl, rfl⟩ | ⟨idx, g, rfl, rfl⟩ <;>
    · simp only [evalPrimCall, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at hNext
      split at hNext
      · simp at hNext
      · assumption
  intro m hm g w
  have := nextLiveSlot_none hScan (m - start) g w
  rwa [List.getElem?_drop, show start + (m - start) = m by omega] at this

/-- **Deterministic Slot Retirement at 32-Bit Generation Exhaustion (`SlotMap`):**
    When `slotGen ≥ u32Max`, removing the slot vacates it WITHOUT pushing `idx` back onto
    `freeList` — preventing 32-bit generation wraparound and ABA reuse permanently! -/
theorem slotMapRemove_retires_at_u32Max {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid idx gen : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {v : Val} {tSm : Ty} {mn : String}
    (hNonNeg : 0 ≤ idx) (hLt : idx < Int.ofNat slots.length)
    (hGet : slots[idx.toNat]? = some (gen, some v))
    (hExhaust : gen ≥ Int.ofNat u32Max) :
    evalPrimCall prog step ids .slotMapRemove
      [.slotMap uid slots freeList liveLen, .slotId uid idx gen] (.tuple [tSm, .adt mn]) =
      .ok ids (.tuple [.slotMap uid (slots.set idx.toNat (gen, none)) freeList (liveLen - 1), .ctor mn 1 [v]]) := by
  unfold evalPrimCall
  have hNotOob : (uid != uid || decide (idx < 0) || decide (idx ≥ Int.ofNat slots.length)) = false := by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp only [hNotOob, Bool.false_eq_true, ↓reduceIte, hGet, beq_self_eq_true, hExhaust]

/-- **Generational ABA-Freedom (`SlotMap`):**
    Removing a live slot `(uid, idx, gen)` (with `gen < u32Max`) and immediately reusing the
    EXACT same slot index `idx` via `SlotMap.insert` yields a fresh handle with generation `gen + 1`;
    the stale handle `(uid, idx, gen)` STILL returns `Nothing`, while the new handle returns `Just v2`! -/
theorem slotMapRemove_then_insert_aba_free {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid idx gen : Int} {slots : List (Int × Option Val)} {liveLen : Nat}
    {v v2 : Val} {tSm : Ty} {mn : String}
    (hNonNeg : 0 ≤ idx) (hLt : idx < Int.ofNat slots.length)
    (hRange : inI64Range idx = true)
    (hGet : slots[idx.toNat]? = some (gen, some v))
    (hGenLt : gen < Int.ofNat u32Max) :
    let sm1 := Val.slotMap uid (slots.set idx.toNat (gen + 1, none)) [idx.toNat] (liveLen - 1)
    let sm2 := Val.slotMap uid ((slots.set idx.toNat (gen + 1, none)).set idx.toNat (gen + 1, some v2)) [] (liveLen - 1 + 1)
    let id2 := Val.slotId uid idx (gen + 1)
    evalPrimCall prog step ids .slotMapRemove
      [.slotMap uid slots [] liveLen, .slotId uid idx gen] (.tuple [tSm, .adt mn]) =
      .ok ids (.tuple [sm1, .ctor mn 1 [v]]) ∧
    evalBinary .slotMapInsert sm1 v2 = .ok (.tuple [sm2, id2]) ∧
    evalPrimCall prog step ids .slotMapGet [sm2, .slotId uid idx gen] (.adt mn) = .ok ids (.ctor mn 0 []) ∧
    evalPrimCall prog step ids .slotMapGet [sm2, id2] (.adt mn) = .ok ids (.ctor mn 1 [v2]) := by
  have hOfNat : Int.ofNat idx.toNat = idx := Int.toNat_of_nonneg hNonNeg
  have hIdxLt : idx.toNat < slots.length := by
    rw [← hOfNat] at hLt
    exact Int.ofNat_lt.mp hLt
  have hNotOob : (uid != uid || decide (idx < 0) || decide (idx ≥ Int.ofNat slots.length)) = false := by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have hNotEx : ¬(gen ≥ Int.ofNat u32Max) := by omega
  have hLen1 : (slots.set idx.toNat (gen + 1, none)).length = slots.length := List.length_set
  have hLen2 : ((slots.set idx.toNat (gen + 1, none)).set idx.toNat (gen + 1, some v2)).length = slots.length := by
    simp
  have hSet1 : (slots.set idx.toNat (gen + 1, none))[idx.toNat]? = some (gen + 1, none) :=
    List.getElem?_set_self hIdxLt
  have hSet2 : ((slots.set idx.toNat (gen + 1, none)).set idx.toNat (gen + 1, some v2))[idx.toNat]? =
      some (gen + 1, some v2) :=
    List.getElem?_set_self (by simpa [hLen1] using hIdxLt)
  have hGenNe : (gen + 1 == gen) = false := beq_false_of_ne (by omega)
  have hChk : checkedI64 (Int.ofNat idx.toNat) = .ok idx := by
    rw [hOfNat]; unfold checkedI64; simp only [hRange, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalPrimCall
    simp only [hNotOob, Bool.false_eq_true, ↓reduceIte, hGet, beq_self_eq_true, hNotEx, List.nil_append]
  · unfold evalBinary
    simp only [hSet1, hChk]
  · unfold evalPrimCall
    simp only [hLen2, hNotOob, Bool.false_eq_true, ↓reduceIte, hSet2, hGenNe]
  · unfold evalPrimCall
    simp only [hLen2, hNotOob, Bool.false_eq_true, ↓reduceIte, hSet2, beq_self_eq_true]

/-- **Deterministic Slot Retirement at 24-Bit Generation Exhaustion (`CompactSlotMap`):**
    When `slotGen ≥ 16777215` (`0xFFFFFF`), `CompactSlotMap.remove` permanently retires the slot. -/
theorem compactSlotMapRemove_retires_at_24bit {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid idx gen : Int} {slots : List (Int × Option Val)} {freeList : List Nat} {liveLen : Nat}
    {v : Val} {tSm : Ty} {mn : String}
    (hNonNeg : 0 ≤ idx) (hLt : idx < Int.ofNat slots.length)
    (hGet : slots[idx.toNat]? = some (gen, some v))
    (hExhaust : gen ≥ 16777215) :
    evalPrimCall prog step ids .compactSlotMapRemove
      [.compactSlotMap uid slots freeList liveLen, .compactSlotId uid idx gen] (.tuple [tSm, .adt mn]) =
      .ok ids (.tuple [.compactSlotMap uid (slots.set idx.toNat (gen, none)) freeList (liveLen - 1), .ctor mn 1 [v]]) := by
  unfold evalPrimCall
  have hNotOob : (uid != uid || decide (idx < 0) || decide (idx ≥ Int.ofNat slots.length)) = false := by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp only [hNotOob, Bool.false_eq_true, ↓reduceIte, hGet, beq_self_eq_true, hExhaust]

/-- **Generational ABA-Freedom (`CompactSlotMap`):**
    Removing a live slot (with `gen < 16777215`) and reusing the same index via
    `CompactSlotMap.insert` bumps generation to `gen + 1`; stale handle still returns `Nothing`. -/
theorem compactSlotMapRemove_then_insert_aba_free {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid idx gen : Int} {slots : List (Int × Option Val)} {liveLen : Nat}
    {v v2 : Val} {tSm : Ty} {mn : String}
    (hNonNeg : 0 ≤ idx) (hLt : idx < Int.ofNat slots.length)
    (hRange : inI64Range idx = true)
    (hGet : slots[idx.toNat]? = some (gen, some v))
    (hGenLt : gen < 16777215) :
    let sm1 := Val.compactSlotMap uid (slots.set idx.toNat (gen + 1, none)) [idx.toNat] (liveLen - 1)
    let sm2 := Val.compactSlotMap uid ((slots.set idx.toNat (gen + 1, none)).set idx.toNat (gen + 1, some v2)) [] (liveLen - 1 + 1)
    let id2 := Val.compactSlotId uid idx (gen + 1)
    evalPrimCall prog step ids .compactSlotMapRemove
      [.compactSlotMap uid slots [] liveLen, .compactSlotId uid idx gen] (.tuple [tSm, .adt mn]) =
      .ok ids (.tuple [sm1, .ctor mn 1 [v]]) ∧
    evalBinary .compactSlotMapInsert sm1 v2 = .ok (.tuple [sm2, id2]) ∧
    evalPrimCall prog step ids .compactSlotMapGet [sm2, .compactSlotId uid idx gen] (.adt mn) = .ok ids (.ctor mn 0 []) ∧
    evalPrimCall prog step ids .compactSlotMapGet [sm2, id2] (.adt mn) = .ok ids (.ctor mn 1 [v2]) := by
  have hOfNat : Int.ofNat idx.toNat = idx := Int.toNat_of_nonneg hNonNeg
  have hIdxLt : idx.toNat < slots.length := by
    rw [← hOfNat] at hLt
    exact Int.ofNat_lt.mp hLt
  have hNotOob : (uid != uid || decide (idx < 0) || decide (idx ≥ Int.ofNat slots.length)) = false := by
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  have hNotEx : ¬(gen ≥ 16777215) := by omega
  have hLen1 : (slots.set idx.toNat (gen + 1, none)).length = slots.length := List.length_set
  have hLen2 : ((slots.set idx.toNat (gen + 1, none)).set idx.toNat (gen + 1, some v2)).length = slots.length := by
    simp
  have hSet1 : (slots.set idx.toNat (gen + 1, none))[idx.toNat]? = some (gen + 1, none) :=
    List.getElem?_set_self hIdxLt
  have hSet2 : ((slots.set idx.toNat (gen + 1, none)).set idx.toNat (gen + 1, some v2))[idx.toNat]? =
      some (gen + 1, some v2) :=
    List.getElem?_set_self (by simpa [hLen1] using hIdxLt)
  have hGenNe : (gen + 1 == gen) = false := beq_false_of_ne (by omega)
  have hChk : checkedI64 (Int.ofNat idx.toNat) = .ok idx := by
    rw [hOfNat]; unfold checkedI64; simp only [hRange, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalPrimCall
    simp only [hNotOob, Bool.false_eq_true, ↓reduceIte, hGet, beq_self_eq_true, hNotEx, List.nil_append]
  · unfold evalBinary
    simp only [hSet1, hChk]
  · unfold evalPrimCall
    simp only [hLen2, hNotOob, Bool.false_eq_true, ↓reduceIte, hSet2, hGenNe]
  · unfold evalPrimCall
    simp only [hLen2, hNotOob, Bool.false_eq_true, ↓reduceIte, hSet2, beq_self_eq_true]

/-- **`SecondaryMap` Exact `liveLen` Preservation Across `set`, `remove`, and `clear`.** -/
theorem secMapClear_liveInv (uid : Int) (slots : List (Int × Option Val)) (liveLen : Nat) (k v : Ty) :
    evalUnary .secMapClear (.secondaryMap uid slots liveLen) (.secondaryMap k v) =
      .ok (.secondaryMap uid (slots.map (fun (g, _) => (g, none))) 0) ∧
    0 = countLiveSlots (slots.map (fun (g, _) => (g, none))) :=
  ⟨rfl, (countLiveSlots_map_none slots).symm⟩

theorem secMapSet_liveInv {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid uid' idUid idx gen : Int} {slots slots' : List (Int × Option Val)}
    {liveLen liveLen' : Nat} {newVal : Val} {retTy : Ty}
    (hLen : liveLen = countLiveSlots slots)
    (hEq : evalPrimCall prog step ids .secMapSet
      [.secondaryMap uid slots liveLen, .slotId idUid idx gen, newVal] retTy =
      .ok ids (.secondaryMap uid' slots' liveLen')) :
    liveLen' = countLiveSlots slots' := by
  unfold evalPrimCall at hEq
  dsimp only at hEq
  split at hEq
  · cases hEq
  · generalize hPad : (if slots.length ≥ idx.toNat + 1 then slots else slots ++ List.replicate (idx.toNat + 1 - slots.length) (-1, none)) = padded at hEq
    have hPadLen : countLiveSlots padded = countLiveSlots slots := by
      rw [← hPad]; split
      · rfl
      · exact countLiveSlots_append_replicate_none slots _ _
    cases hGet : padded[idx.toNat]? with
    | none => simp [hGet] at hEq
    | some pair =>
      rcases pair with ⟨slotGen, oldOpt⟩
      simp only [hGet] at hEq
      split at hEq
      · cases hEq
      · simp only [StepResult.ok.injEq, true_and, Val.secondaryMap.injEq] at hEq
        rcases hEq with ⟨_, rfl, rfl⟩
        cases oldOpt with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [countLiveSlots_set_none_to_some hGet, hPadLen, hLen]
        | some oldV =>
          simp only [Option.isSome_some, ↓reduceIte]
          rw [countLiveSlots_set_some_to_some hGet, hPadLen, hLen]

theorem secMapRemove_liveInv {prog : CoreProgram} {step : EvalStep} {ids : ContainerIds}
    {uid uid' idUid idx gen : Int} {slots slots' : List (Int × Option Val)}
    {liveLen liveLen' : Nat} {resVal : Val} {tSec : Ty} {mn : String}
    (hLen : liveLen = countLiveSlots slots)
    (hEq : evalPrimCall prog step ids .secMapRemove
      [.secondaryMap uid slots liveLen, .slotId idUid idx gen] (.tuple [tSec, .adt mn]) =
      .ok ids (.tuple [.secondaryMap uid' slots' liveLen', resVal])) :
    liveLen' = countLiveSlots slots' := by
  unfold evalPrimCall at hEq
  dsimp only at hEq
  split at hEq
  · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.secondaryMap.injEq] at hEq
    rcases hEq with ⟨⟨_, rfl, rfl⟩, _⟩; exact hLen
  · cases hGet : slots[idx.toNat]? with
    | none =>
      simp only [hGet, StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.secondaryMap.injEq] at hEq
      rcases hEq with ⟨⟨_, rfl, rfl⟩, _⟩; exact hLen
    | some pair =>
      rcases pair with ⟨slotGen, ov⟩
      cases ov with
      | none =>
        simp only [hGet, StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.secondaryMap.injEq] at hEq
        rcases hEq with ⟨⟨_, rfl, rfl⟩, _⟩; exact hLen
      | some v =>
        simp only [hGet] at hEq
        split at hEq
        · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.secondaryMap.injEq] at hEq
          rcases hEq with ⟨⟨_, rfl, rfl⟩, _⟩
          rw [countLiveSlots_set_some_to_none hGet, hLen]
        · simp only [StepResult.ok.injEq, true_and, Val.tuple.injEq, List.cons.injEq, Val.secondaryMap.injEq] at hEq
          rcases hEq with ⟨⟨_, rfl, rfl⟩, _⟩; exact hLen

end Xylem.Core
