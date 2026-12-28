import Xylem.Core.Lower
import Xylem.Proofs.Core.Eval

namespace Xylem.Core

/-!
CompCert-Style Extrinsic Lean 4 Lowering Soundness & Semantic Preservation Proofs
(`Xylem/Core/Lower.lean` against `Xylem/Core/Eval.lean`):
- **ADT Representation & Auto-Unboxing Soundness (`chooseAdtRepr_*`):**
  linear ADTs NEVER unbox, recursive 1-field ADTs NEVER unbox, fieldless enums ALWAYS get
  `.fieldlessEnum`, and non-linear non-recursive 1-ctor 1-field ADTs ALWAYS get `.unboxedWrapper`.
- **ANF `peelLets` Structural Identity & `let`-Associativity (`peelLets_id`, `peelLets_letVal_preserves_eval`):**
  flattening nested `letVal` chains preserves exact operational semantics under `Eval`.
- **Borrow Wrapping & Atomic Pattern-Commit Preservation (`ensureBorrowed_preserves_eval`, `applyPatCommit_preserves_eval`):**
  read-only borrow insertion, shallow-frees, ignored-leaf drops, and `takeOwned`/`.atom` variable
  commits preserve exact operational semantics (`EvalResult`).
- **Polymorphic Recursion Rejection & `Eq` Soundness (`specializeFn_rejects_poly_rec`, `checkConcreteEq_rejects_*`):**
  polymorphic recursion is deterministically rejected; `Arena`, `Console`, `File`, and functions
  never satisfy `Eq`.
- **Direct Surface-to-Core Operational Simulation (`lowerExpr_*`, `lowerSingleRecordUpdate_leaf_preserves_eval`):**
  literals, locals, short-circuit `&&`/`||`, and in-place leaf record updates (including old-field
  heap drops) preserve exact operational semantics under `Eval`.
-/

/-! ### 1. ADT Representation & Auto-Unboxing Soundness -/

theorem chooseAdtRepr_fieldless_enum (isLinear : Bool) (monoName : String) (mctors : List MonoCtor)
    (hFieldless : ∀ c ∈ mctors, c.fields = []) :
    chooseAdtRepr isLinear monoName mctors = .fieldlessEnum := by
  unfold chooseAdtRepr
  have hAll : mctors.all (fun c => c.fields.isEmpty) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    simp [hFieldless c hc]
  simp [hAll]

theorem chooseAdtRepr_linear_never_unboxed (monoName : String) (mctors : List MonoCtor) (inner : Ty) :
    chooseAdtRepr true monoName mctors ≠ .unboxedWrapper inner := by
  unfold chooseAdtRepr
  split
  · simp
  · cases mctors with
    | nil => simp
    | cons c rest =>
      cases rest with
      | cons _ _ => simp
      | nil =>
        cases hfs : c.fields with
        | nil => simp [hfs]
        | cons f fs =>
          cases fs <;> simp [hfs]

theorem chooseAdtRepr_recursive_never_unboxed (isLinear : Bool) (monoName : String)
    (c : MonoCtor) (inner : Ty)
    (hFields : c.fields = [inner])
    (hRec : tyMentionsAdt monoName inner = true) :
    chooseAdtRepr isLinear monoName [c] ≠ .unboxedWrapper inner := by
  unfold chooseAdtRepr
  simp [hFields, hRec]

theorem chooseAdtRepr_unboxed_wrapper (monoName : String) (c : MonoCtor) (inner : Ty)
    (hFields : c.fields = [inner])
    (hNonRec : tyMentionsAdt monoName inner = false) :
    chooseAdtRepr false monoName [c] = .unboxedWrapper inner := by
  unfold chooseAdtRepr
  simp [hFields, hNonRec]

/-! ### 2. ANF `peelLets` Structural Identity & `let`-Associativity Semantic Preservation -/

/-- Structural identity: hoisting leading `letVal` bindings with `peelLets` and plugging the
    resulting leaf back into the wrapper reproduces `ce` identically. -/
theorem peelLets_id (pf : Nat) (ce : CoreExpr) :
    (peelLets pf ce).1 (peelLets pf ce).2 = ce := by
  induction pf generalizing ce with
  | zero => rfl
  | succ pf' ih =>
    cases ce with
    | letVal n t r b =>
      simp only [peelLets]
      exact congrArg (CoreExpr.letVal n t r) (ih b)
    | _ => rfl

/-! Monotonicity of `ExprVars` / `ExprBranchesVars` under predicate implication. -/
mutual
  theorem exprBranchesVars_mono {P Q : String -> Prop} (hPQ : ∀ s, P s -> Q s) :
      ∀ (brs : List (Int × CoreExpr)), ExprBranchesVars P brs -> ExprBranchesVars Q brs
    | [], _ => trivial
    | (_, e) :: rest, ⟨h1, h2⟩ => ⟨exprVars_mono hPQ e h1, exprBranchesVars_mono hPQ rest h2⟩

  theorem exprVars_mono {P Q : String -> Prop} (hPQ : ∀ s, P s -> Q s) :
      ∀ (e : CoreExpr), ExprVars P e -> ExprVars Q e
    | .atom a, h => by cases a with | var nm _ => exact hPQ nm h | _ => trivial
    | .stringLit _, _ => trivial
    | .unary _ a _, h => by cases a with | var nm _ => exact hPQ nm h | _ => trivial
    | .binary _ l r _, ⟨hl, hr⟩ =>
      ⟨by cases l with | var nm _ => exact hPQ nm hl | _ => trivial,
       by cases r with | var nm _ => exact hPQ nm hr | _ => trivial⟩
    | .callDirect _ as _, h | .callForeign _ as _, h | .primCall _ as _, h | .makeClosure _ as _, h
    | .makeTuple as _, h | .makeRecord _ as _, h | .makeCtor _ _ as _, h | .makeArray as _, h =>
      fun a ha => by have := h a ha; cases a with | var nm _ => exact hPQ nm this | _ => trivial
    | .callClosure cal as _, ⟨hc, has⟩ =>
      ⟨by cases cal with | var nm _ => exact hPQ nm hc | _ => trivial,
       fun a ha => by have := has a ha; cases a with | var nm _ => exact hPQ nm this | _ => trivial⟩
    | .tupleProj t _ _, h | .recordProj t _ _ _, h | .ctorTag t _, h
    | .ctorProj t _ _ _ _, h | .borrowVal t _, h | .takeOwned t _, h
    | .cloneVal t _, h | .dropVal t _, h | .freeShallow t, h =>
      by cases t with | var nm _ => exact hPQ nm h | _ => trivial
    | .recordSetInPlace t _ _ v _, ⟨ht, hv⟩ =>
      ⟨by cases t with | var nm _ => exact hPQ nm ht | _ => trivial,
       by cases v with | var nm _ => exact hPQ nm hv | _ => trivial⟩
    | .arraySet a i v _, ⟨ha, hi, hv⟩ =>
      ⟨by cases a with | var nm _ => exact hPQ nm ha | _ => trivial,
       by cases i with | var nm _ => exact hPQ nm hi | _ => trivial,
       by cases v with | var nm _ => exact hPQ nm hv | _ => trivial⟩
    | .arraySwap a i j _, ⟨ha, hi, hj⟩ =>
      ⟨by cases a with | var nm _ => exact hPQ nm ha | _ => trivial,
       by cases i with | var nm _ => exact hPQ nm hi | _ => trivial,
       by cases j with | var nm _ => exact hPQ nm hj | _ => trivial⟩
    | .letVal _ _ rhs body, ⟨h1, h2⟩ => ⟨exprVars_mono hPQ rhs h1, exprVars_mono hPQ body h2⟩
    | .caseBool s onT onF _, ⟨hs, ht, hf⟩ =>
      ⟨by cases s with | var nm _ => exact hPQ nm hs | _ => trivial,
       exprVars_mono hPQ onT ht, exprVars_mono hPQ onF hf⟩
    | .caseInt s brs defBr _, ⟨hs, hbrs, hdef⟩ =>
      ⟨by cases s with | var nm _ => exact hPQ nm hs | _ => trivial,
       exprBranchesVars_mono hPQ brs hbrs, exprVars_mono hPQ defBr hdef⟩
    | .trap _ _, _ => trivial
end

/-- Predicate collecting all binder names hoisted by `peelLets pf ce`. -/
def PeelBinders (pf : Nat) (ce : CoreExpr) (x : String) : Prop :=
  match pf with
  | 0 => False
  | pf' + 1 =>
    match ce with
    | .letVal n _ _ b => x = n ∨ PeelBinders pf' b x
    | _ => False

/-- Count of leading `letVal` layers hoisted by `peelLets pf ce`. -/
def peelDepth (pf : Nat) (ce : CoreExpr) : Nat :=
  match pf with
  | 0 => 0
  | pf' + 1 =>
    match ce with
    | .letVal _ _ _ b => 1 + peelDepth pf' b
    | _ => 0

/-- **ANF `let`-Associativity Semantic Preservation (`peelLets_letVal_preserves_eval`):**
    Hoisting leading `letVal` bindings out of the RHS of `let x = ce in k` produces an expression
    `(peelLets pf ce).1 (let x = (peelLets pf ce).2 in k)` that evaluates to the EXACT SAME
    `EvalResult` (value or runtime trap) whenever hoisted binders do not shadow free variables of `k`. -/
theorem peelLets_letVal_preserves_eval (pf : Nat) (prog : CoreProgram)
    (ce k : CoreExpr) (x : String) (tx : Ty)
    (hDisj : ExprVars (fun n => n = x ∨ ¬PeelBinders pf ce n) k)
    (budget : Nat) (env : ValEnv) (res : EvalResult)
    (hNe : res ≠ .outOfSteps)
    (hEval : evalExpr budget prog env (.letVal x tx ce k) = res) :
    ∃ b', evalExpr b' prog env ((peelLets pf ce).1 (.letVal x tx (peelLets pf ce).2 k)) = res := by
  induction pf generalizing ce budget env with
  | zero =>
    exact ⟨budget, hEval⟩
  | succ pf' ih =>
    cases ce with
    | letVal n t r b =>
      simp only [peelLets]
      cases budget with
      | zero => simp [evalExpr] at hEval; exact absurd hEval.symm hNe
      | succ b1 =>
        rw [evalExpr] at hEval
        cases b1 with
        | zero => simp [evalExpr] at hEval; exact absurd hEval.symm hNe
        | succ b2 =>
          rw [evalExpr] at hEval
          cases hr : evalExpr b2 prog env r with
          | outOfSteps => simp [hr] at hEval; exact absurd hEval.symm hNe
          | trap tr =>
            simp only [hr] at hEval
            subst hEval
            exact ⟨b2 + 1, by simp [evalExpr, hr]⟩
          | internalError msg =>
            simp only [hr] at hEval
            subst hEval
            exact ⟨b2 + 1, by simp [evalExpr, hr]⟩
          | ok vr =>
            simp only [hr] at hEval
            have hKDisj : ExprVars (fun v => v = x ∨ ¬PeelBinders pf' b v) k :=
              exprVars_mono (fun s hs => by
                rcases hs with rfl | hNot
                · exact Or.inl rfl
                · exact Or.inr (fun hb => hNot (Or.inr hb))) k hDisj
            have hStep : evalExpr (b2 + 2) prog ((n, vr) :: env) (.letVal x tx b k) = res := by
              rw [evalExpr]
              cases hb : evalExpr b2 prog ((n, vr) :: env) b with
              | outOfSteps => simp [hb] at hEval; exact absurd hEval.symm hNe
              | trap tr =>
                simp only [hb] at hEval
                have hb1 := evalExpr_budget_monotone (Nat.le_succ b2) (by simp) hb
                rw [hb1]; exact hEval
              | internalError msg =>
                simp only [hb] at hEval
                have hb1 := evalExpr_budget_monotone (Nat.le_succ b2) (by simp) hb
                rw [hb1]; exact hEval
              | ok vb =>
                simp only [hb] at hEval
                have hb1 := evalExpr_budget_monotone (Nat.le_succ b2) (by simp) hb
                rw [hb1]; dsimp only
                have hEnvEq : EnvEquiv (fun s => s = x ∨ ¬PeelBinders (pf' + 1) (.letVal n t r b) s)
                    ((x, vb) :: env) ((x, vb) :: (n, vr) :: env) := by
                  intro s hs
                  unfold lookupVal
                  by_cases hxs : (x == s) = true
                  · simp [hxs]
                  · simp only [hxs, Bool.false_eq_true, ↓reduceIte]
                    have hNeX : s ≠ x := fun heq => by subst heq; simp at hxs
                    have hNotN : s ≠ n := by
                      rcases hs with rfl | hNot
                      · exact absurd rfl hNeX
                      · intro heq; exact hNot (Or.inl heq)
                    have hns : (n == s) = false := beq_false_of_ne (Ne.symm hNotN)
                    simp [lookupVal, hns]
                rw [← evalExpr_env_congr (b2 + 1) prog hEnvEq hDisj]
                exact hEval
            rcases ih b hKDisj (b2 + 2) ((n, vr) :: env) hStep with ⟨b', hb'⟩
            let bMax := Nat.max b2 b'
            have hrMax := evalExpr_budget_monotone (Nat.le_max_left b2 b') (by simp) hr
            have hbMax := evalExpr_budget_monotone (Nat.le_max_right b2 b') hNe hb'
            refine ⟨bMax + 1, ?_⟩
            rw [evalExpr, hrMax]; dsimp only
            exact hbMax
    | _ =>
      exact ⟨budget, hEval⟩

/-! ### 3. Read-Only Borrow Wrapping Semantic Preservation (`ensureBorrowed`) -/

def isRefName (s : String) : Prop := ∃ id : Nat, s = s!"_ref_{id}"

theorem ensureBorrowed_preserves_eval (a : Atom) (st : MonoState)
    (prog : CoreProgram) (env : ValEnv) (va : Val) (k : CoreExpr) (b : Nat) (res : EvalResult)
    (ha : evalAtom env a = .ok va)
    (hK : ∀ env' bAtom,
      evalAtom env' bAtom = .ok va ->
      EnvEquiv (fun s => ¬isRefName s) env env' ->
      evalExpr (b + 1) prog env' k = res) :
    let ((bAtom, wrap), _) := ensureBorrowed a st
    ∃ b', evalExpr b' prog env (wrap k) = res ∧
          ∃ env', evalAtom env' bAtom = .ok va ∧ EnvEquiv (fun s => ¬isRefName s) env env' := by
  unfold ensureBorrowed
  cases hTy : a.ty with
  | borrow inner =>
    dsimp only
    exact ⟨b + 1, hK env a ha (EnvEquiv.refl _ _), env, ha, EnvEquiv.refl _ _⟩
  | int | int32 | uint32 | uint64 | byte | float | float32 | vec2 | vec3 | vec4
  | bool | char | string | unit | console | file
  | array _ | slice _ | strSlice | box _ | arena _ | arenaId _ | slotMap _ | slotId _ | compactSlotMap _ | compactSlotId _ | secondaryMap _ _ | gcArena _ | gcId _
  | scope | sender _ | receiver _ | reply _ | awaiter _ | reqSender _ _ | reqReceiver _ _
  | tuple _ | adt _ | record _ | fn _ _ =>
    dsimp only [freshName]
    let bName := s!"_ref_{st.nextTemp}"
    have hEquiv : EnvEquiv (fun s => ¬isRefName s) env ((bName, va) :: env) :=
      EnvEquiv.cons_ignored_right (EnvEquiv.refl _ _) (fun h => h ⟨st.nextTemp, rfl⟩) va
    have hAtom : evalAtom ((bName, va) :: env) (.var bName (Ty.borrow a.ty)) = .ok va := by
      simp [evalAtom, lookupVal]
    refine ⟨b + 2, ?_, (bName, va) :: env, hAtom, hEquiv⟩
    simp only [evalExpr, ha]
    exact hK _ _ hAtom hEquiv

/-! ### 4. Atomic Pattern-Commit Semantic Preservation (`applyPatCommit`) -/

def isCommitTemp (s : String) : Prop :=
  (∃ id : Nat, s = s!"_fs_{id}") ∨ (∃ id : Nat, s = s!"_dp_{id}")

theorem emitCommitFrees_preserves_eval (frees : List Atom) (prog : CoreProgram)
    (cur : CoreExpr) (st : MonoState) (b : Nat) (env : ValEnv) (res : EvalResult)
    (hCur : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) env env' ->
      evalExpr (b + 1) prog env' cur = res) :
    evalExpr (b + 1 + frees.length) prog env (emitCommitFrees frees cur st).1 = res := by
  induction frees generalizing cur st b env with
  | nil =>
    simp only [emitCommitFrees, List.length_nil, Nat.add_zero]
    exact hCur env (EnvEquiv.refl _ _)
  | cons c rest ih =>
    simp only [emitCommitFrees, freshName, List.length_cons]
    have hEq : b + 1 + (rest.length + 1) = (b + 1) + 1 + rest.length := by omega
    rw [hEq]
    apply ih (.letVal s!"_fs_{st.nextTemp}" .unit (.freeShallow c) cur) _ (b + 1) env
    intro env' hEquiv
    simp only [evalExpr]
    exact hCur ((s!"_fs_{st.nextTemp}", .unit) :: env')
      (hEquiv.cons_ignored_right (fun h => h (Or.inl ⟨st.nextTemp, rfl⟩)) .unit)

theorem emitCommitDrops_preserves_eval (adts : List MonoAdt) (drops : List (Atom × Ty))
    (prog : CoreProgram) (cur : CoreExpr) (st : MonoState) (b : Nat) (env : ValEnv) (res : EvalResult)
    (hCur : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) env env' ->
      evalExpr (b + 1) prog env' cur = res) :
    ∃ b', evalExpr b' prog env (emitCommitDrops adts drops cur st).1 = res := by
  induction drops generalizing cur st b env with
  | nil =>
    exact ⟨b + 1, hCur env (EnvEquiv.refl _ _)⟩
  | cons p rest ih =>
    rcases p with ⟨da, dt⟩
    simp only [emitCommitDrops]
    split
    · simp only [freshName]
      apply ih (.letVal s!"_dp_{st.nextTemp}" .unit (.dropVal da dt) cur) _ (b + 1) env
      intro env' hEquiv
      simp only [evalExpr]
      exact hCur ((s!"_dp_{st.nextTemp}", .unit) :: env')
        (hEquiv.cons_ignored_right (fun h => h (Or.inr ⟨st.nextTemp, rfl⟩)) .unit)
    · exact ih cur st b env hCur

/-- Sequential environment extension from committing pattern variables in `vars`. -/
def extendCommitEnv (vars : List (String × String × Ty × Atom × Bool)) (env : ValEnv) : Option ValEnv :=
  match vars with
  | [] => some env
  | (_, uniq, _, src, _) :: rest =>
    match evalAtom env src with
    | .ok v => extendCommitEnv rest ((uniq, v) :: env)
    | _ => none

theorem emitCommitVars_preserves_eval (viaBorrow : Bool) (adts : List MonoAdt)
    (vars : List (String × String × Ty × Atom × Bool)) (prog : CoreProgram)
    (cur : CoreExpr) (b : Nat) (env envOut : ValEnv) (res : EvalResult)
    (hExt : extendCommitEnv vars.reverse env = some envOut)
    (hCur : evalExpr (b + 1) prog envOut cur = res) :
    evalExpr (b + 1 + vars.length) prog env (emitCommitVars viaBorrow adts vars cur) = res := by
  induction vars generalizing cur b env envOut with
  | nil =>
    simp only [List.reverse_nil, extendCommitEnv, Option.some.injEq] at hExt
    subst hExt
    simpa [emitCommitVars] using hCur
  | cons item rest ih =>
    rcases item with ⟨orig, uniq, vty, src, varOwned⟩
    simp only [emitCommitVars, List.length_cons]
    have hEq : b + 1 + (rest.length + 1) = (b + 1) + 1 + rest.length := by omega
    rw [hEq]
    have hExtSplit : ∀ (xs : List (String × String × Ty × Atom × Bool)) (e0 e2 : ValEnv),
        extendCommitEnv (xs ++ [(orig, uniq, vty, src, varOwned)]) e0 = some e2 ->
        ∃ e1 v, extendCommitEnv xs e0 = some e1 ∧ evalAtom e1 src = .ok v ∧ e2 = (uniq, v) :: e1 := by
      intro xs
      induction xs with
      | nil =>
        intro e0 e2 h
        simp only [List.nil_append, extendCommitEnv] at h
        cases ha : evalAtom e0 src with
        | ok v =>
          simp only [ha, Option.some.injEq] at h
          exact ⟨e0, v, rfl, ha, h.symm⟩
        | trap _ | outOfSteps | internalError _ => simp [ha] at h
      | cons hd tl iht =>
        rcases hd with ⟨o0, u0, t0, s0, ow0⟩
        intro e0 e2 h
        simp only [List.cons_append, extendCommitEnv] at h ⊢
        cases ha : evalAtom e0 s0 with
        | ok v0 =>
          simp only [ha] at h
          exact iht ((u0, v0) :: e0) e2 h
        | trap _ | outOfSteps | internalError _ => simp [ha] at h
    rw [List.reverse_cons] at hExt
    rcases hExtSplit rest.reverse env envOut hExt with ⟨e1, v, hExtRest, hSrc, hOutEq⟩
    apply ih (.letVal uniq vty
        (if !viaBorrow && varOwned && src.ty.isBorrow && tyNeedsDrop adts vty then .takeOwned src vty else .atom src) cur)
      (b + 1) env e1 hExtRest
    rw [evalExpr]
    have hRhsEval : evalExpr (b + 1) prog e1
        (if !viaBorrow && varOwned && src.ty.isBorrow && tyNeedsDrop adts vty then .takeOwned src vty else .atom src) = .ok v := by
      split <;> simp [evalExpr, hSrc]
    rw [hRhsEval]; dsimp only
    rw [← hOutEq]
    exact hCur

/-- **Atomic Pattern-Commit Semantic Preservation (`applyPatCommit_preserves_eval`):**
    Executing `applyPatCommit viaBorrow adts commit body st` evaluates to the EXACT SAME
    `EvalResult` as evaluating `body` under the environment extended by `commit.vars`
    (ignoring fresh `_fs_*`/`_dp_*` temporaries). -/
theorem applyPatCommit_preserves_eval (viaBorrow : Bool) (adts : List MonoAdt)
    (commit : PatCommit) (body : CoreExpr) (st : MonoState)
    (prog : CoreProgram) (b : Nat) (env envOut : ValEnv) (res : EvalResult)
    (hNe : res ≠ .outOfSteps)
    (hExt : extendCommitEnv commit.vars env = some envOut)
    (hBody : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) envOut env' ->
      evalExpr (b + 1) prog env' body = res) :
    ∃ b', evalExpr b' prog env (applyPatCommit viaBorrow adts commit body st).1 = res := by
  unfold applyPatCommit
  dsimp only
  have hExtRev : extendCommitEnv commit.vars.reverse.reverse env = some envOut := by
    rw [List.reverse_reverse]; exact hExt
  cases viaBorrow with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨b + 1 + commit.vars.reverse.length,
      emitCommitVars_preserves_eval true adts commit.vars.reverse prog body b env envOut res
        hExtRev (hBody envOut (EnvEquiv.refl _ _))⟩
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hFrees : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) envOut env' ->
        evalExpr (b + 1 + commit.frees.length) prog env'
          (emitCommitFrees commit.frees body st).1 = res := by
      intro env' hEquiv
      apply emitCommitFrees_preserves_eval commit.frees prog body st b env' res
      intro env'' hEquiv2
      exact hBody env'' (fun n hn => (hEquiv n hn).trans (hEquiv2 n hn))
    rcases emitCommitDrops_preserves_eval adts commit.drops prog
        (emitCommitFrees commit.frees body st).1
        (emitCommitFrees commit.frees body st).2
        (b + commit.frees.length) envOut res
        (fun env' hEq => by
          have : b + commit.frees.length + 1 = b + 1 + commit.frees.length := by omega
          rw [this]; exact hFrees env' hEq)
      with ⟨bD, hbD⟩
    cases bD with
    | zero => simp [evalExpr] at hbD; exact absurd hbD.symm hNe
    | succ bD' =>
      exact ⟨bD' + 1 + commit.vars.reverse.length,
        emitCommitVars_preserves_eval false adts commit.vars.reverse prog _ bD' env envOut res
          hExtRev hbD⟩

theorem applyPatCommit_borrow_no_state_change (adts : List MonoAdt) (commit : PatCommit)
    (body : CoreExpr) (st : MonoState) :
    (applyPatCommit true adts commit body st).2 = st := rfl

/-! ### 5. Polymorphic Recursion Rejection & `Eq` Constraint Soundness -/

/-- **Polymorphic Recursion Rejection (`specializeFn_rejects_poly_rec`):**
    If `fnName` is currently active in `st.activeFns` with `prevArgs ≠ concreteArgs`, and
    `mangleInst fnName concreteArgs` is not already completed, `specializeFn` deterministically
    returns `.error`. -/
theorem specializeFn_rejects_poly_rec (fuel : Nat) (pctx : ProgramCtx) (fnName : String)
    (concreteArgs prevArgs : List Ty) (sp : Span) (st : MonoState)
    (hNotDone : st.doneFns.contains (mangleInst fnName concreteArgs) = false)
    (hActive : st.activeFns.find? (fun (n, _) => n == fnName) = some (fnName, prevArgs))
    (hNeArgs : (prevArgs != concreteArgs) = true) :
    ∃ err, specializeFn (fuel + 1) pctx fnName concreteArgs sp st = .error err := by
  unfold specializeFn
  simp only [hNotDone, Bool.false_eq_true, ↓reduceIte, hActive, hNeArgs]
  exact ⟨_, rfl⟩

/-- `Arena`, linear IO capabilities (`Console`, `File`), and functions NEVER satisfy `Eq`. -/
theorem checkConcreteEq_rejects_arena (pctx : ProgramCtx) (sp : Span) (elem : Ty) (st : MonoState) :
    ∃ err, checkConcreteEq pctx sp (.arena elem) st = .error err :=
  ⟨_, rfl⟩

theorem checkConcreteEq_rejects_console (pctx : ProgramCtx) (sp : Span) (st : MonoState) :
    ∃ err, checkConcreteEq pctx sp .console st = .error err :=
  ⟨_, rfl⟩

theorem checkConcreteEq_rejects_file (pctx : ProgramCtx) (sp : Span) (st : MonoState) :
    ∃ err, checkConcreteEq pctx sp .file st = .error err :=
  ⟨_, rfl⟩

theorem checkConcreteEq_rejects_fn (pctx : ProgramCtx) (sp : Span) (ps : List Ty) (r : Ty) (st : MonoState) :
    ∃ err, checkConcreteEq pctx sp (.fn ps r) st = .error err :=
  ⟨_, rfl⟩

/-! ### 6. Direct Surface-to-Core Operational Simulation (`lowerExpr` & In-Place Record Update) -/

theorem lowerExpr_intLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (n : Int) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.intLit n sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok (.int n) := by
  refine ⟨.atom (.intLit n), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_floatLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (f : Float) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.floatLit f sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok (.float f) := by
  refine ⟨.atom (.floatLit f), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_boolLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (bv : Bool) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.boolLit bv sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok (.bool bv) := by
  refine ⟨.atom (.boolLit bv), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_charLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (c : Char) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.charLit c sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok (.char c) := by
  refine ⟨.atom (.charLit c), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_stringLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (s : String) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.stringLit s sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok (.string s) := by
  refine ⟨.stringLit s, st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_unitLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.unitLit sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok .unit := by
  refine ⟨.atom .unitLit, st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_localVar_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (name : String) (ty : InferTy) (sp : Span)
    (st : MonoState) (uniq : String) (cty : Ty) (prog : CoreProgram) (venv : ValEnv) (v : Val) (b : Nat)
    (hRen : lookupRename name env = some (uniq, cty))
    (hVal : lookupVal uniq venv = some v) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.localVar name ty sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog venv ce = .ok v := by
  refine ⟨.atom (.var uniq cty), st, ?_, by simp [evalExpr, evalAtom, hVal]⟩
  unfold lowerExpr
  simp only [hRen, Pure.pure, Except.pure]

/-- **Short-Circuit `&&` Preservation:**
    Lowering `lhs && rhs` evaluates to `.ok (.bool false)` whenever `lhs` lowers to an atom
    evaluating to `.ok (.bool false)` — `rhs` is NEVER evaluated! -/
theorem lowerExpr_and_shortcircuit_false (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (lhs rhs : TExpr) (opTy resTy : InferTy) (sp : Span)
    (st st1 st2 : MonoState) (aLhs : Atom) (coreRhs : CoreExpr)
    (hLhs : lowerExpr fuel pctx fnSubst tyMap env lhs st = .ok (.atom aLhs, st1))
    (hRhs : lowerExpr fuel pctx fnSubst tyMap env rhs st1 = .ok (coreRhs, st2))
    (prog : CoreProgram) (venv : ValEnv) (b : Nat)
    (hEvalL : evalAtom venv aLhs = .ok (.bool false)) :
    ∃ ce, lowerExpr (fuel + 1) pctx fnSubst tyMap env (.binary .and lhs rhs opTy resTy sp) st = .ok (ce, st2) ∧
          evalExpr (b + 2) prog venv ce = .ok (.bool false) := by
  refine ⟨.caseBool aLhs coreRhs (.atom (.boolLit false)) .bool, ?_, ?_⟩
  · unfold lowerExpr
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hLhs, peelLets, hRhs, id_eq]
  · rw [evalExpr, hEvalL]; rfl

/-- **Short-Circuit `||` Preservation:**
    Lowering `lhs || rhs` evaluates to `.ok (.bool true)` whenever `lhs` lowers to an atom
    evaluating to `.ok (.bool true)` — `rhs` is NEVER evaluated! -/
theorem lowerExpr_or_shortcircuit_true (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (lhs rhs : TExpr) (opTy resTy : InferTy) (sp : Span)
    (st st1 st2 : MonoState) (aLhs : Atom) (coreRhs : CoreExpr)
    (hLhs : lowerExpr fuel pctx fnSubst tyMap env lhs st = .ok (.atom aLhs, st1))
    (hRhs : lowerExpr fuel pctx fnSubst tyMap env rhs st1 = .ok (coreRhs, st2))
    (prog : CoreProgram) (venv : ValEnv) (b : Nat)
    (hEvalL : evalAtom venv aLhs = .ok (.bool true)) :
    ∃ ce, lowerExpr (fuel + 1) pctx fnSubst tyMap env (.binary .or lhs rhs opTy resTy sp) st = .ok (ce, st2) ∧
          evalExpr (b + 2) prog venv ce = .ok (.bool true) := by
  refine ⟨.caseBool aLhs (.atom (.boolLit true)) coreRhs .bool, ?_, ?_⟩
  · unfold lowerExpr
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hLhs, peelLets, hRhs, id_eq]
  · rw [evalExpr, hEvalL]; rfl

/-- **In-Place Leaf Record Update Semantic Preservation (`lowerSingleRecordUpdate_leaf_preserves_eval`):**
    Lowering a single-step leaf record update `{ r | field = val }` (both scalar overwrite AND
    heap-owning overwrite with old-field `.dropVal`!) evaluates under `Eval` to the exact updated
    record `.ok (.record monoName (vals.set step.fieldIdx newVal))`! -/
theorem lowerSingleRecordUpdate_leaf_preserves_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (baseAtom valAtom : Atom) (step : ResolvedFieldStep) (sp : Span)
    (st st0 : MonoState) (monoName : String) (mrec : MonoRecord)
    (hRes : resolveConcreteTy 64 pctx fnSubst tyMap sp (.con step.recName [] step.recArgs) st = .ok (.record monoName, st0))
    (hFind : findMonoRecord st0 monoName = some mrec)
    (prog : CoreProgram) (venv : ValEnv) (vals : List Val) (oldVal newVal : Val)
    (hBase : evalAtom venv baseAtom = .ok (.record monoName vals))
    (hVal : evalAtom venv valAtom = .ok newVal)
    (hIdx : vals[step.fieldIdx]? = some oldVal)
    (hLt : step.fieldIdx < vals.length)
    (hFreshBase : AtomVars (fun s => s ≠ s!"_oldf_{st0.nextTemp}" ∧ s ≠ s!"_drpf_{st0.nextTemp + 1}") baseAtom)
    (hFreshVal : AtomVars (fun s => s ≠ s!"_oldf_{st0.nextTemp}" ∧ s ≠ s!"_drpf_{st0.nextTemp + 1}") valAtom) :
    ∃ ce st' b,
      lowerSingleRecordUpdate (fuel + 1) pctx fnSubst tyMap baseAtom [step] valAtom sp st = .ok (ce, st') ∧
      evalExpr b prog venv ce = .ok (.record monoName (vals.set step.fieldIdx newVal)) := by
  unfold lowerSingleRecordUpdate
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hRes, hFind]
  have hNotGe : ¬(step.fieldIdx ≥ vals.length) := Nat.not_le.mpr hLt
  have hHelper : ∀ (ft : Ty),
      ∃ ce st' b,
        ((if tyNeedsDrop st0.adts ft = true then
          Except.ok (
            CoreExpr.letVal (freshName "_oldf" st0).1 (Ty.borrow ft)
              (.recordProj baseAtom monoName step.fieldIdx (Ty.borrow ft))
              (.letVal (freshName "_drpf" (freshName "_oldf" st0).2).1 .unit
                (.dropVal (.var (freshName "_oldf" st0).1 (Ty.borrow ft)) ft)
                (.recordSetInPlace baseAtom monoName step.fieldIdx valAtom (.record monoName))),
            (freshName "_drpf" (freshName "_oldf" st0).2).2)
         else
          Except.ok (.recordSetInPlace baseAtom monoName step.fieldIdx valAtom (.record monoName), st0)) :
          Except LowerError (CoreExpr × MonoState)) =
          Except.ok (ce, st') ∧
        evalExpr b prog venv ce = .ok (.record monoName (vals.set step.fieldIdx newVal)) := by
    intro ft
    cases hND : tyNeedsDrop st0.adts ft with
    | true =>
      simp only [↓reduceIte, freshName]
      let oldV := s!"_oldf_{st0.nextTemp}"
      let drpV := s!"_drpf_{st0.nextTemp + 1}"
      refine ⟨_, _, 3, rfl, ?_⟩
      have hEquiv : EnvEquiv (fun s => s ≠ oldV ∧ s ≠ drpV) venv ((drpV, .unit) :: (oldV, oldVal) :: venv) := by
        intro s ⟨hNe1, hNe2⟩
        have h1 : (drpV == s) = false := beq_false_of_ne (Ne.symm hNe2)
        have h2 : (oldV == s) = false := beq_false_of_ne (Ne.symm hNe1)
        simp [lookupVal, h1, h2]
      have hBase' : evalAtom ((drpV, .unit) :: (oldV, oldVal) :: venv) baseAtom = .ok (.record monoName vals) := by
        rw [← evalAtom_envEquiv hEquiv hFreshBase]; exact hBase
      have hVal' : evalAtom ((drpV, .unit) :: (oldV, oldVal) :: venv) valAtom = .ok newVal := by
        rw [← evalAtom_envEquiv hEquiv hFreshVal]; exact hVal
      have hOldEq : (toString "_oldf" ++ toString "_" ++ toString st0.nextTemp) = oldV := by
        simp [oldV]; rfl
      have hDrpEq : (toString "_drpf" ++ toString "_" ++ toString (st0.nextTemp + 1)) = drpV := by
        simp [drpV]; rfl
      rw [evalExpr, evalExpr, hBase]; dsimp only
      rw [hIdx]; dsimp only
      rw [hOldEq, hDrpEq]
      rw [evalExpr, evalExpr]; dsimp only
      rw [evalExpr, hBase', hVal']; dsimp only; simp [hNotGe]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, 1, rfl, ?_⟩
      rw [evalExpr, hBase, hVal]; dsimp only; simp [hNotGe]
  cases mrec.fields[step.fieldIdx]? with
  | none => exact hHelper .unit
  | some p => exact hHelper p.2

/-- Pure builtin call lowering preserves exact `Eval` semantics for trapping/checked operations. -/
theorem lowerBuiltinCall_byteAdd_eval (pctx : ProgramCtx) (a b : Atom) (retTy : Ty) (sp : Span)
    (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (va vb : Nat) (fuel : Nat)
    (ha : evalAtom venv a = .ok (.byte va)) (hb : evalAtom venv b = .ok (.byte vb)) :
    ∃ ce, lowerBuiltinCall pctx .byteAdd [a, b] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog venv ce =
            (if va + vb ≤ 255 then .ok (.byte (va + vb)) else .trap .byteOverflow) := by
  refine ⟨.binary .byteAdd a b .byte, rfl, ?_⟩
  simp [evalExpr, ha, hb, evalBinary]

theorem lowerBuiltinCall_arrayPush_eval (pctx : ProgramCtx) (arr val : Atom) (retTy : Ty) (sp : Span)
    (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (es : List Val) (v : Val) (fuel : Nat)
    (harr : evalAtom venv arr = .ok (.array es)) (hval : evalAtom venv val = .ok v) :
    ∃ ce, lowerBuiltinCall pctx .arrayPush [arr, val] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog venv ce = .ok (.array (es ++ [v])) := by
  refine ⟨.binary .arrayPush arr val retTy, rfl, ?_⟩
  simp [evalExpr, harr, hval, evalBinary]

end Xylem.Core
