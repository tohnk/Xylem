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
  commits preserve exact operational semantics (`StepResult`).
- **Polymorphic Recursion Rejection & `Eq` Soundness (`specializeFn_rejects_poly_rec`, `checkConcreteEq_rejects_*`):**
  polymorphic recursion is deterministically rejected; `Arena`, `Console`, `File`, and functions
  never satisfy `Eq`.
- **Direct Surface-to-Core Operational Simulation (`lowerExpr_*`, `lowerSingleRecordUpdate_leaf_preserves_eval`, `lowerBuiltinCall_*`):**
  literals (Stage 1–2), locals, short-circuit `&&`/`||`, in-place leaf record updates (including
  old-field heap drops), and Stage 2–7 builtins preserve exact operational semantics under `Eval`.
- **Vector Component Updates (`lowerSingleRecordUpdate_vec_preserves_eval`):**
  replacing one component of a `Vec2`/`Vec3`/`Vec4` keeps the others and never traps.
- **Total Structural Mangler Injectivity (`mangleTy_injective`, `mangleInst_injective_args`, `mangleInst_injective_full`):**
  proves that `mangleTy` is globally injective across ALL 41 `Ty` constructors at arbitrary depth
  (zero fuel truncation) via an explicit prefix parser roundtrip, and that `mangleInst` is
  injective on type-argument lists (unconditionally) and jointly on `(base, args)` whenever `base`
  contains no `"$$"` and does not end with `'$'`.
- **Complete `chooseAdtRepr`, Fail-Closed Depth Guards & Stage 2–7 `Eq`/`Ord`/`Hash` Soundness:**
  exhaustive classification of `chooseAdtRepr`, fuel-zero fail-closed rejection of `resolveConcreteTy`,
  `lowerExpr`, and all four synthesis passes (`Eq`, `Ord`, `Hash`, `Debug`), and complete rejection
  of all Stage 4–7 non-`Eq`/non-`Ord`/non-`Hash` containers, capabilities, vectors, and functions.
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

variable {ids : ContainerIds}

/-- **ANF `let`-Associativity Semantic Preservation (`peelLets_letVal_preserves_eval`):**
    Hoisting leading `letVal` bindings out of the RHS of `let x = ce in k` produces an expression
    `(peelLets pf ce).1 (let x = (peelLets pf ce).2 in k)` that evaluates to the EXACT SAME
    `StepResult` (value or runtime trap) whenever hoisted binders do not shadow free variables of `k`. -/
theorem peelLets_letVal_preserves_eval (pf : Nat) (prog : CoreProgram)
    (ce k : CoreExpr) (x : String) (tx : Ty)
    (hDisj : ExprVars (fun n => n = x ∨ ¬PeelBinders pf ce n) k)
    (budget : Nat) (env : ValEnv) (res : StepResult)
    (hNe : res ≠ .outOfSteps)
    (hEval : evalExpr budget prog ids env (.letVal x tx ce k) = res) :
    ∃ b', evalExpr b' prog ids env ((peelLets pf ce).1 (.letVal x tx (peelLets pf ce).2 k)) = res := by
  induction pf generalizing ids ce budget env with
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
          cases hr : evalExpr b2 prog ids env r with
          | outOfSteps => simp [hr] at hEval; exact absurd hEval.symm hNe
          | trap tr =>
            simp only [hr] at hEval
            subst hEval
            exact ⟨b2 + 1, by simp [evalExpr, hr]⟩
          | internalError msg =>
            simp only [hr] at hEval
            subst hEval
            exact ⟨b2 + 1, by simp [evalExpr, hr]⟩
          | ok next vr =>
            simp only [hr] at hEval
            have hKDisj : ExprVars (fun v => v = x ∨ ¬PeelBinders pf' b v) k :=
              exprVars_mono (fun s hs => by
                rcases hs with rfl | hNot
                · exact Or.inl rfl
                · exact Or.inr (fun hb => hNot (Or.inr hb))) k hDisj
            have hStep : evalExpr (b2 + 2) prog next ((n, vr) :: env) (.letVal x tx b k) = res := by
              rw [evalExpr]
              cases hb : evalExpr b2 prog next ((n, vr) :: env) b with
              | outOfSteps => simp [hb] at hEval; exact absurd hEval.symm hNe
              | trap tr =>
                simp only [hb] at hEval
                have hb1 := evalExpr_budget_monotone (Nat.le_succ b2) (by simp) hb
                rw [hb1]; exact hEval
              | internalError msg =>
                simp only [hb] at hEval
                have hb1 := evalExpr_budget_monotone (Nat.le_succ b2) (by simp) hb
                rw [hb1]; exact hEval
              | ok afterBody vb =>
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
    (prog : CoreProgram) (env : ValEnv) (va : Val) (k : CoreExpr) (b : Nat) (res : StepResult)
    (ha : evalAtom env a = .ok va)
    (hK : ∀ env' bAtom,
      evalAtom env' bAtom = .ok va ->
      EnvEquiv (fun s => ¬isRefName s) env env' ->
      evalExpr (b + 1) prog ids env' k = res) :
    let ((bAtom, wrap), _) := ensureBorrowed a st
    ∃ b', evalExpr b' prog ids env (wrap k) = res ∧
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
    (cur : CoreExpr) (st : MonoState) (b : Nat) (env : ValEnv) (res : StepResult)
    (hCur : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) env env' ->
      evalExpr (b + 1) prog ids env' cur = res) :
    evalExpr (b + 1 + frees.length) prog ids env (emitCommitFrees frees cur st).1 = res := by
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
    (prog : CoreProgram) (cur : CoreExpr) (st : MonoState) (b : Nat) (env : ValEnv) (res : StepResult)
    (hCur : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) env env' ->
      evalExpr (b + 1) prog ids env' cur = res) :
    ∃ b', evalExpr b' prog ids env (emitCommitDrops adts drops cur st).1 = res := by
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
    (cur : CoreExpr) (b : Nat) (env envOut : ValEnv) (res : StepResult)
    (hExt : extendCommitEnv vars.reverse env = some envOut)
    (hCur : evalExpr (b + 1) prog ids envOut cur = res) :
    evalExpr (b + 1 + vars.length) prog ids env (emitCommitVars viaBorrow adts vars cur) = res := by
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
    have hRhsEval : evalExpr (b + 1) prog ids e1
        (if !viaBorrow && varOwned && src.ty.isBorrow && tyNeedsDrop adts vty then .takeOwned src vty else .atom src) = .ok ids v := by
      split <;> simp [evalExpr, EvalResult.withIds, hSrc]
    rw [hRhsEval]; dsimp only
    rw [← hOutEq]
    exact hCur

/-- **Atomic Pattern-Commit Semantic Preservation (`applyPatCommit_preserves_eval`):**
    Executing `applyPatCommit viaBorrow adts commit body st` evaluates to the EXACT SAME
    `StepResult` as evaluating `body` under the environment extended by `commit.vars`
    (ignoring fresh `_fs_*`/`_dp_*` temporaries). -/
theorem applyPatCommit_preserves_eval (viaBorrow : Bool) (adts : List MonoAdt)
    (commit : PatCommit) (body : CoreExpr) (st : MonoState)
    (prog : CoreProgram) (b : Nat) (env envOut : ValEnv) (res : StepResult)
    (hNe : res ≠ .outOfSteps)
    (hExt : extendCommitEnv commit.vars env = some envOut)
    (hBody : ∀ env', EnvEquiv (fun s => ¬isCommitTemp s) envOut env' ->
      evalExpr (b + 1) prog ids env' body = res) :
    ∃ b', evalExpr b' prog ids env (applyPatCommit viaBorrow adts commit body st).1 = res := by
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
        evalExpr (b + 1 + commit.frees.length) prog ids env'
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
              evalExpr (b + 1) prog ids venv ce = .ok ids (.int n) := by
  refine ⟨.atom (.intLit n), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_floatLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (f : Float) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.floatLit f sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.float f) := by
  refine ⟨.atom (.floatLit f), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_boolLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (bv : Bool) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.boolLit bv sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.bool bv) := by
  refine ⟨.atom (.boolLit bv), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_charLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (c : Char) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.charLit c sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.char c) := by
  refine ⟨.atom (.charLit c), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_stringLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (s : String) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.stringLit s sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.string s) := by
  refine ⟨.stringLit s, st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_unitLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.unitLit sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids .unit := by
  refine ⟨.atom .unitLit, st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_localVar_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (name : String) (ty : InferTy) (sp : Span)
    (st : MonoState) (uniq : String) (cty : Ty) (prog : CoreProgram) (venv : ValEnv) (v : Val) (b : Nat)
    (hRen : lookupRename name env = some (uniq, cty))
    (hVal : lookupVal uniq venv = some v) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.localVar name ty sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids v := by
  refine ⟨.atom (.var uniq cty), st, ?_, by simp [evalExpr, EvalResult.withIds, evalAtom, hVal]⟩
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
          evalExpr (b + 2) prog ids venv ce = .ok ids (.bool false) := by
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
          evalExpr (b + 2) prog ids venv ce = .ok ids (.bool true) := by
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
    (hRec : vecDim? step.recName = none)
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
      evalExpr b prog ids venv ce = .ok ids (.record monoName (vals.set step.fieldIdx newVal)) := by
  unfold lowerSingleRecordUpdate
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hRec, hRes, hFind]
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
        evalExpr b prog ids venv ce = .ok ids (.record monoName (vals.set step.fieldIdx newVal)) := by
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
theorem lowerBuiltinCall_arrayGet_eval (pctx : ProgramCtx) (a i : Atom) (retTy : Ty) (sp : Span)
    (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (es : List Val) (idx : Int) (fuel : Nat)
    (ha : evalAtom venv a = .ok (.array es)) (hi : evalAtom venv i = .ok (.int idx)) :
    ∃ ce, lowerBuiltinCall pctx .arrayGet [a, i] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce =
            (if idx < 0 || idx >= Int.ofNat es.length then .trap .indexOutOfBounds
             else match es[idx.toNat]? with
               | some v => .ok ids v
               | none => .trap .indexOutOfBounds) := by
  refine ⟨.binary .arrayGet a i retTy, rfl, ?_⟩
  rw [evalExpr, ha, hi]; simp only [evalBinary]; split <;> cases es[idx.toNat]? <;> rfl

theorem lowerBuiltinCall_arrayPush_eval (pctx : ProgramCtx) (arr val : Atom) (retTy : Ty) (sp : Span)
    (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (es : List Val) (v : Val) (fuel : Nat)
    (harr : evalAtom venv arr = .ok (.array es)) (hval : evalAtom venv val = .ok v) :
    ∃ ce, lowerBuiltinCall pctx .arrayPush [arr, val] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = .ok ids (.array (es ++ [v])) := by
  refine ⟨.binary .arrayPush arr val retTy, rfl, ?_⟩
  simp [evalExpr, EvalResult.withIds, harr, hval, evalBinary]

/-! ### 7. Total Structural Mangler Injectivity (`mangleTy` & `mangleInst`) -/

theorem mangleTyList_eq_map (ts : List Ty) :
    mangleTyList ts = ts.map mangleTy := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [mangleTyList, ih]

private theorem toList_intercalate_u_singleton (s : String) :
    (String.intercalate "_" [s]).toList = s.toList := by
  simp

private theorem toList_intercalate_u_cons_cons (a b : String) (rest : List String) :
    (String.intercalate "_" (a :: b :: rest)).toList =
      a.toList ++ '_' :: (String.intercalate "_" (b :: rest)).toList := by
  simp [List.intercalate]

private def isMangleDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def parseMangleNatGo (acc : Nat) : List Char -> Nat × List Char
  | c :: rest =>
    if isMangleDigit c then
      parseMangleNatGo (acc * 10 + (c.toNat - '0'.toNat)) rest
    else (acc, c :: rest)
  | [] => (acc, [])

private theorem mangleDigitChar_parse (d : Nat) (hd : d < 10) :
    isMangleDigit (Nat.digitChar d) = true ∧ (Nat.digitChar d).toNat - '0'.toNat = d := by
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

private theorem parseMangleNatGo_toDigitsCore (fuel n : Nat) (ds : List Char) (hLt : n < fuel) :
    parseMangleNatGo 0 (Nat.toDigitsCore 10 fuel n ds) = parseMangleNatGo n ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel' ih =>
    unfold Nat.toDigitsCore
    dsimp only
    have hMod : n % 10 < 10 := Nat.mod_lt n (by decide)
    have ⟨hDig, hVal⟩ := mangleDigitChar_parse (n % 10) hMod
    split
    · rename_i hDiv0
      simp only [parseMangleNatGo, hDig, ↓reduceIte, hVal, Nat.zero_mul, Nat.zero_add]
      have hEq : n % 10 = n := by omega
      rw [hEq]
    · rename_i hDivNe
      have hSub : n / 10 < fuel' := by omega
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) hSub]
      simp only [parseMangleNatGo, hDig, ↓reduceIte, hVal]
      have hEq : n / 10 * 10 + n % 10 = n := by omega
      rw [hEq]

private theorem parseMangleNat_toString (n : Nat) (sep : Char) (rest : List Char)
    (hSep : isMangleDigit sep = false) :
    parseMangleNatGo 0 ((toString n).toList ++ sep :: rest) = (n, sep :: rest) := by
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
  rw [hStr, hApp, parseMangleNatGo_toDigitsCore (n + 1) n (sep :: rest) (Nat.lt_succ_self n)]
  simp [parseMangleNatGo, hSep]

private theorem toString_nat_cons_digit (n : Nat) :
    ∃ d ds, (toString n).toList = d :: ds ∧ isMangleDigit d = true := by
  have hStr : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    change (Nat.repr n).toList = _
    unfold Nat.repr Nat.toDigits
    simp [String.toList_ofList]
  rw [hStr]
  have hGen : ∀ (f m : Nat) (acc : List Char), 0 < f ->
      ∃ d tl, Nat.toDigitsCore 10 f m acc = d :: tl ∧ isMangleDigit d = true := by
    intro f
    induction f with
    | zero => intro _ _ h; omega
    | succ f' ih =>
      intro m acc _
      unfold Nat.toDigitsCore
      dsimp only
      have hDig := (mangleDigitChar_parse (m % 10) (Nat.mod_lt m (by decide))).1
      split
      · exact ⟨Nat.digitChar (m % 10), acc, rfl, hDig⟩
      · cases f' with
        | zero => exact ⟨Nat.digitChar (m % 10), acc, rfl, hDig⟩
        | succ f'' => exact ih (m / 10) (Nat.digitChar (m % 10) :: acc) (Nat.succ_pos f'')
  exact hGen (n + 1) n [] (Nat.succ_pos n)

private def parseMangleLenStr (cs : List Char) : Option (String × List Char) :=
  let (len, rem) := parseMangleNatGo 0 cs
  match rem with
  | '_' :: tail =>
    if tail.length >= len then
      some (String.ofList (tail.take len), tail.drop len)
    else none
  | _ => none

private theorem parseMangleLenStr_roundtrip (s : String) (rest : List Char) :
    parseMangleLenStr ((toString s.length).toList ++ '_' :: (s.toList ++ rest)) = some (s, rest) := by
  unfold parseMangleLenStr
  rw [parseMangleNat_toString s.length '_' (s.toList ++ rest) (by decide)]
  dsimp only
  have hLen : s.length = s.toList.length := by rw [String.length_toList]
  have hTake : (s.toList ++ rest).take s.length = s.toList := by
    rw [hLen]; exact List.take_left
  have hDrop : (s.toList ++ rest).drop s.length = rest := by
    rw [hLen]; exact List.drop_left
  simp only
  rw [hTake, hDrop]
  simp [hLen]

private def parseUnderscoreSep {α : Type} (parseOne : List Char -> Option (α × List Char)) :
    Nat -> List Char -> Option (List α × List Char)
  | 0, rem => some ([], rem)
  | 1, rem =>
    match parseOne rem with
    | some (x, r1) => some ([x], r1)
    | none => none
  | cnt' + 2, rem =>
    match parseOne rem with
    | some (x, '_' :: r1) =>
      match parseUnderscoreSep parseOne (cnt' + 1) r1 with
      | some (xs, r2) => some (x :: xs, r2)
      | none => none
    | _ => none

private def parseUnaryWrap (parseOne : List Char -> Option (Ty × List Char))
    (mk : Ty -> Ty) (r : List Char) : Option (Ty × List Char) :=
  match parseOne r with
  | some (e, '_' :: 'E' :: r2) => some (mk e, r2)
  | _ => none

private def parseBinaryWrap (parseOne : List Char -> Option (Ty × List Char))
    (mk : Ty -> Ty -> Ty) (r : List Char) : Option (Ty × List Char) :=
  match parseOne r with
  | some (a, '_' :: r1) =>
    match parseOne r1 with
    | some (b, '_' :: 'E' :: r2) => some (mk a b, r2)
    | _ => none
  | _ => none

private def parseMangleTy (fuel : Nat) (cs : List Char) : Option (Ty × List Char) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cs with
    | 'I' :: 'n' :: 't' :: '3' :: '2' :: r => some (.int32, r)
    | 'I' :: 'n' :: 't' :: r => some (.int, r)
    | 'U' :: r =>
      match r with
      | 'I' :: 'n' :: 't' :: '3' :: '2' :: r1 => some (.uint32, r1)
      | 'I' :: 'n' :: 't' :: '6' :: '4' :: r1 => some (.uint64, r1)
      | 'n' :: 'i' :: 't' :: r1 => some (.unit, r1)
      | _ => none
    | 'B' :: r =>
      match r with
      | 'y' :: 't' :: 'e' :: r1 => some (.byte, r1)
      | 'o' :: 'o' :: 'l' :: r1 => some (.bool, r1)
      | 'o' :: 'x' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .box r1
      | _ => none
    | 'F' :: r =>
      match r with
      | 'l' :: 'o' :: 'a' :: 't' :: '3' :: '2' :: r1 => some (.float32, r1)
      | 'l' :: 'o' :: 'a' :: 't' :: r1 => some (.float, r1)
      | 'i' :: 'l' :: 'e' :: r1 => some (.file, r1)
      | 'n' :: r1 =>
        let (cnt, r2) := parseMangleNatGo 0 r1
        match r2 with
        | '_' :: r3 =>
          match parseUnderscoreSep (parseMangleTy fuel') cnt r3 with
          | some (ps, '_' :: 'R' :: '_' :: r4) =>
            match parseMangleTy fuel' r4 with
            | some (ret, '_' :: 'E' :: r5) => some (.fn ps ret, r5)
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | 'V' :: r =>
      match r with
      | 'e' :: 'c' :: '2' :: r1 => some (.vec2, r1)
      | 'e' :: 'c' :: '3' :: r1 => some (.vec3, r1)
      | 'e' :: 'c' :: '4' :: r1 => some (.vec4, r1)
      | _ => none
    | 'C' :: r =>
      match r with
      | 'h' :: 'a' :: 'r' :: r1 => some (.char, r1)
      | 'o' :: 'n' :: 's' :: 'o' :: 'l' :: 'e' :: r1 => some (.console, r1)
      | 's' :: 'm' :: 'p' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .compactSlotMap r1
      | 's' :: 'i' :: 'd' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .compactSlotId r1
      | _ => none
    | 'S' :: r =>
      match r with
      | 't' :: 'r' :: 'i' :: 'n' :: 'g' :: r1 => some (.string, r1)
      | 't' :: 'r' :: 'S' :: 'l' :: 'c' :: r1 => some (.strSlice, r1)
      | 'l' :: 'c' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .slice r1
      | 'm' :: 'p' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .slotMap r1
      | 'i' :: 'd' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .slotId r1
      | 'e' :: 'c' :: '_' :: r1 => parseBinaryWrap (parseMangleTy fuel') .secondaryMap r1
      | 'c' :: 'o' :: 'p' :: 'e' :: r1 => some (.scope, r1)
      | 'n' :: 'd' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .sender r1
      | _ => none
    | 'G' :: r =>
      match r with
      | 'c' :: 'a' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .gcArena r1
      | 'i' :: 'd' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .gcId r1
      | _ => none
    | 'T' :: 'u' :: 'p' :: r =>
      let (cnt, r1) := parseMangleNatGo 0 r
      match r1 with
      | '_' :: r2 =>
        match parseUnderscoreSep (parseMangleTy fuel') cnt r2 with
        | some (es, '_' :: 'E' :: r3) => some (.tuple es, r3)
        | _ => none
      | _ => none
    | 'A' :: c :: r =>
      if isMangleDigit c then
        match parseMangleLenStr (c :: r) with
        | some (n, r1) => some (.adt n, r1)
        | none => none
      else
        match c :: r with
        | 'r' :: 'r' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .array r1
        | 'r' :: 'n' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .arena r1
        | 'i' :: 'd' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .arenaId r1
        | 'w' :: 't' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .awaiter r1
        | _ => none
    | 'R' :: c :: r =>
      if isMangleDigit c then
        match parseMangleLenStr (c :: r) with
        | some (n, r1) => some (.record n, r1)
        | none => none
      else
        match c :: r with
        | 'c' :: 'v' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .receiver r1
        | 'p' :: 'l' :: '_' :: r1 => parseUnaryWrap (parseMangleTy fuel') .reply r1
        | 'q' :: 's' :: '_' :: r1 => parseBinaryWrap (parseMangleTy fuel') .reqSender r1
        | 'q' :: 'r' :: '_' :: r1 => parseBinaryWrap (parseMangleTy fuel') .reqReceiver r1
        | 'e' :: 'f' :: '_' :: r1 =>
          match parseMangleTy fuel' r1 with
          | some (inner, r2) => some (.borrow inner, r2)
          | none => none
        | _ => none
    | _ => none

private def ValidMangleTail (rest : List Char) : Prop :=
  rest = [] ∨ rest.head? = some '_'

mutual
  private def tyListDepth : List Ty -> Nat
    | [] => 0
    | t :: ts => Nat.max (tyDepth t) (tyListDepth ts)

  private def tyDepth : Ty -> Nat
    | .array e | .slice e | .box e | .arena e | .arenaId e
    | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e
    | .gcArena e | .gcId e | .sender e | .receiver e | .reply e
    | .awaiter e | .borrow e => tyDepth e + 1
    | .secondaryMap k v | .reqSender k v | .reqReceiver k v =>
      Nat.max (tyDepth k) (tyDepth v) + 1
    | .tuple es => tyListDepth es + 1
    | .fn ps r => Nat.max (tyListDepth ps) (tyDepth r) + 1
    | _ => 1
end

mutual
  private theorem parseMangleTyList_roundtrip :
      ∀ (ts : List Ty) (tail : List Char) (F : Nat),
      ValidMangleTail tail ->
      tyListDepth ts ≤ F ->
      parseUnderscoreSep (parseMangleTy F) ts.length
        ((String.intercalate "_" (mangleTyList ts)).toList ++ tail) = some (ts, tail)
    | [], tail, _, _, _ => rfl
    | [t0], tail, F, hTail, hLe => by
      simp only [mangleTyList, toList_intercalate_u_singleton, List.length_singleton,
        parseUnderscoreSep]
      have h0 : tyDepth t0 ≤ F := by simpa [tyListDepth] using hLe
      rw [parseMangleTy_roundtrip t0 tail F hTail h0]
    | t0 :: t1 :: trest, tail, F, hTail, hLe => by
      simp only [mangleTyList]
      rw [toList_intercalate_u_cons_cons, List.append_assoc, List.cons_append]
      simp only [List.length_cons, parseUnderscoreSep]
      have hMax : Nat.max (tyDepth t0) (tyListDepth (t1 :: trest)) ≤ F := by
        simpa [tyListDepth] using hLe
      have h0 : tyDepth t0 ≤ F := Nat.le_trans (Nat.le_max_left _ _) hMax
      have hR : tyListDepth (t1 :: trest) ≤ F := Nat.le_trans (Nat.le_max_right _ _) hMax
      rw [parseMangleTy_roundtrip t0 ('_' :: ((String.intercalate "_" (mangleTy t1 :: mangleTyList trest)).toList ++ tail))
          F (Or.inr rfl) h0]
      simp only
      have hSub := parseMangleTyList_roundtrip (t1 :: trest) tail F hTail hR
      simp only [mangleTyList, List.length_cons] at hSub
      rw [hSub]

  private theorem parseMangleTy_roundtrip :
      ∀ (t : Ty) (rest : List Char) (F : Nat),
      ValidMangleTail rest ->
      tyDepth t ≤ F ->
      parseMangleTy F ((mangleTy t).toList ++ rest) = some (t, rest)
    | .int, rest, F, hRest, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        rcases hRest with rfl | hHead
        · rfl
        · cases rest with
          | nil => simp at hHead
          | cons c cs =>
            simp only [List.head?_cons, Option.some.injEq] at hHead
            subst hHead; rfl
    | .int32, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .uint32, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .uint64, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .byte, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .float, rest, F, hRest, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        rcases hRest with rfl | hHead
        · rfl
        · cases rest with
          | nil => simp at hHead
          | cons c cs =>
            simp only [List.head?_cons, Option.some.injEq] at hHead
            subst hHead; rfl
    | .float32, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .vec2, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .vec3, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .vec4, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .bool, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .char, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .string, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .unit, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .console, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .file, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .strSlice, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .scope, rest, F, _, hLe => by
      cases F with | zero => simp [tyDepth] at hLe | succ F' => rfl
    | .array e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.array e)).toList ++ rest =
            'A' :: 'r' :: 'r' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .slice e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.slice e)).toList ++ rest =
            'S' :: 'l' :: 'c' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .box e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.box e)).toList ++ rest =
            'B' :: 'o' :: 'x' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .arena e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.arena e)).toList ++ rest =
            'A' :: 'r' :: 'n' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .arenaId e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.arenaId e)).toList ++ rest =
            'A' :: 'i' :: 'd' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .slotMap e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.slotMap e)).toList ++ rest =
            'S' :: 'm' :: 'p' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .slotId e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.slotId e)).toList ++ rest =
            'S' :: 'i' :: 'd' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .compactSlotMap e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.compactSlotMap e)).toList ++ rest =
            'C' :: 's' :: 'm' :: 'p' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .compactSlotId e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.compactSlotId e)).toList ++ rest =
            'C' :: 's' :: 'i' :: 'd' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .secondaryMap k v, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hMax : Nat.max (tyDepth k) (tyDepth v) ≤ F' := by simp only [tyDepth] at hLe; omega
        have hk : tyDepth k ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hv : tyDepth v ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleTy (.secondaryMap k v)).toList ++ rest =
            'S' :: 'e' :: 'c' :: '_' :: ((mangleTy k).toList ++ '_' :: ((mangleTy v).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseBinaryWrap]
        rw [parseMangleTy_roundtrip k ('_' :: ((mangleTy v).toList ++ '_' :: 'E' :: rest)) F' (Or.inr rfl) hk]
        simp only
        rw [parseMangleTy_roundtrip v ('_' :: 'E' :: rest) F' (Or.inr rfl) hv]; rfl
    | .gcArena e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.gcArena e)).toList ++ rest =
            'G' :: 'c' :: 'a' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .gcId e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.gcId e)).toList ++ rest =
            'G' :: 'i' :: 'd' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .sender e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.sender e)).toList ++ rest =
            'S' :: 'n' :: 'd' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .receiver e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.receiver e)).toList ++ rest =
            'R' :: 'c' :: 'v' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .reply e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.reply e)).toList ++ rest =
            'R' :: 'p' :: 'l' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .awaiter e, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth e ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.awaiter e)).toList ++ rest =
            'A' :: 'w' :: 't' :: '_' :: ((mangleTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseUnaryWrap]
        rw [parseMangleTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .reqSender q r, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hMax : Nat.max (tyDepth q) (tyDepth r) ≤ F' := by simp only [tyDepth] at hLe; omega
        have hq : tyDepth q ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hr : tyDepth r ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleTy (.reqSender q r)).toList ++ rest =
            'R' :: 'q' :: 's' :: '_' :: ((mangleTy q).toList ++ '_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseBinaryWrap]
        rw [parseMangleTy_roundtrip q ('_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest)) F' (Or.inr rfl) hq]
        simp only
        rw [parseMangleTy_roundtrip r ('_' :: 'E' :: rest) F' (Or.inr rfl) hr]; rfl
    | .reqReceiver q r, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hMax : Nat.max (tyDepth q) (tyDepth r) ≤ F' := by simp only [tyDepth] at hLe; omega
        have hq : tyDepth q ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hr : tyDepth r ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleTy (.reqReceiver q r)).toList ++ rest =
            'R' :: 'q' :: 'r' :: '_' :: ((mangleTy q).toList ++ '_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy, parseBinaryWrap]
        rw [parseMangleTy_roundtrip q ('_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest)) F' (Or.inr rfl) hq]
        simp only
        rw [parseMangleTy_roundtrip r ('_' :: 'E' :: rest) F' (Or.inr rfl) hr]; rfl
    | .borrow inner, rest, F, hRest, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hSub : tyDepth inner ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.borrow inner)).toList ++ rest =
            'R' :: 'e' :: 'f' :: '_' :: ((mangleTy inner).toList ++ rest) := by
          simp [mangleTy, String.toList_append]
        rw [hStr]; simp only [parseMangleTy]
        rw [parseMangleTy_roundtrip inner rest F' hRest hSub]; rfl
    | .tuple es, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hEs : tyListDepth es ≤ F' := by simp only [tyDepth] at hLe; omega
        have hStr : (mangleTy (.tuple es)).toList ++ rest =
            'T' :: 'u' :: 'p' :: ((toString es.length).toList ++ '_' ::
              ((String.intercalate "_" (mangleTyList es)).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy]
        rw [parseMangleNat_toString es.length '_' ((String.intercalate "_" (mangleTyList es)).toList ++ '_' :: 'E' :: rest) (by decide)]
        simp only
        rw [parseMangleTyList_roundtrip es ('_' :: 'E' :: rest) F' (Or.inr rfl) hEs]; rfl
    | .adt n, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        rcases toString_nat_cons_digit n.length with ⟨d, ds, hEq, hDig⟩
        have hStr : (mangleTy (.adt n)).toList ++ rest =
            'A' :: d :: (ds ++ '_' :: (n.toList ++ rest)) := by
          have h0 : (mangleTy (.adt n)).toList ++ rest =
              'A' :: ((toString n.length).toList ++ '_' :: (n.toList ++ rest)) := by
            simp [mangleTy, String.toList_append, List.append_assoc]
          rw [h0, hEq]; rfl
        rw [hStr]; simp only [parseMangleTy, hDig, ↓reduceIte]
        have hRestore : d :: (ds ++ '_' :: (n.toList ++ rest)) =
            (toString n.length).toList ++ '_' :: (n.toList ++ rest) := by
          rw [hEq]; rfl
        rw [hRestore, parseMangleLenStr_roundtrip n rest]
    | .record n, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        rcases toString_nat_cons_digit n.length with ⟨d, ds, hEq, hDig⟩
        have hStr : (mangleTy (.record n)).toList ++ rest =
            'R' :: d :: (ds ++ '_' :: (n.toList ++ rest)) := by
          have h0 : (mangleTy (.record n)).toList ++ rest =
              'R' :: ((toString n.length).toList ++ '_' :: (n.toList ++ rest)) := by
            simp [mangleTy, String.toList_append, List.append_assoc]
          rw [h0, hEq]; rfl
        rw [hStr]; simp only [parseMangleTy, hDig, ↓reduceIte]
        have hRestore : d :: (ds ++ '_' :: (n.toList ++ rest)) =
            (toString n.length).toList ++ '_' :: (n.toList ++ rest) := by
          rw [hEq]; rfl
        rw [hRestore, parseMangleLenStr_roundtrip n rest]
    | .fn ps r, rest, F, _, hLe => by
      cases F with
      | zero => simp [tyDepth] at hLe
      | succ F' =>
        have hMax : Nat.max (tyListDepth ps) (tyDepth r) ≤ F' := by simp only [tyDepth] at hLe; omega
        have hPs : tyListDepth ps ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hR : tyDepth r ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleTy (.fn ps r)).toList ++ rest =
            'F' :: 'n' :: ((toString ps.length).toList ++ '_' ::
              ((String.intercalate "_" (mangleTyList ps)).toList ++
                '_' :: 'R' :: '_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest))) := by
          simp [mangleTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleTy]
        rw [parseMangleNat_toString ps.length '_'
          ((String.intercalate "_" (mangleTyList ps)).toList ++
            '_' :: 'R' :: '_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest)) (by decide)]
        simp only
        rw [parseMangleTyList_roundtrip ps ('_' :: 'R' :: '_' :: ((mangleTy r).toList ++ '_' :: 'E' :: rest))
          F' (Or.inr rfl) hPs]
        simp only
        rw [parseMangleTy_roundtrip r ('_' :: 'E' :: rest) F' (Or.inr rfl) hR]; rfl
end

/-- **Global Structural Injectivity of `mangleTy`:**
    Two concrete `Ty` values of arbitrary nesting depth that mangle to the same string are
    strictly identical (`t1 = t2`). Covers all 41 `Ty` constructors with zero fuel truncation. -/
theorem mangleTy_injective (t1 t2 : Ty) (h : mangleTy t1 = mangleTy t2) : t1 = t2 := by
  let F := Nat.max (tyDepth t1) (tyDepth t2)
  have p1 := parseMangleTy_roundtrip t1 [] F (Or.inl rfl) (Nat.le_max_left _ _)
  have p2 := parseMangleTy_roundtrip t2 [] F (Or.inl rfl) (Nat.le_max_right _ _)
  simp only [List.append_nil] at p1 p2
  rw [h] at p1
  rw [p1] at p2
  injection p2 with hPair
  exact (Prod.mk.inj hPair).1

private def parseMangleInstSuffix (F : Nat) (cs : List Char) : Option (List Ty) :=
  let (cnt, rem) := parseMangleNatGo 0 cs
  match rem with
  | '_' :: tail =>
    match parseUnderscoreSep (parseMangleTy F) cnt tail with
    | some (args, []) => some args
    | _ => none
  | _ => none

private theorem parseMangleInstSuffix_roundtrip (args : List Ty) (F : Nat)
    (hLe : tyListDepth args ≤ F) :
    parseMangleInstSuffix F ((toString args.length).toList ++ '_' ::
      (String.intercalate "_" (args.map mangleTy)).toList) = some args := by
  unfold parseMangleInstSuffix
  rw [parseMangleNat_toString args.length '_' (String.intercalate "_" (args.map mangleTy)).toList (by decide)]
  simp only
  rw [← mangleTyList_eq_map]
  have hL := parseMangleTyList_roundtrip args [] F (Or.inl rfl) hLe
  simp only [List.append_nil] at hL
  rw [hL]

/-- **Unconditional Argument-List Injectivity of `mangleInst`:**
    For any base name `base`, two generic instantiations `mangleInst base args1 = mangleInst base args2`
    must have identical type-argument lists (`args1 = args2`). -/
theorem mangleInst_injective_args (base : String) (args1 args2 : List Ty)
    (h : mangleInst base args1 = mangleInst base args2) : args1 = args2 := by
  cases args1 with
  | nil =>
    cases args2 with
    | nil => rfl
    | cons a2 r2 =>
      unfold mangleInst at h
      simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true] at h
      have hLen := congrArg (fun s : String => s.toList.length) h
      simp [String.toList_append] at hLen
  | cons a1 r1 =>
    cases args2 with
    | nil =>
      unfold mangleInst at h
      simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true] at h
      have hLen := congrArg (fun s : String => s.toList.length) h
      simp [String.toList_append] at hLen
    | cons a2 r2 =>
      unfold mangleInst at h
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      have hList := congrArg String.toList h
      simp only [String.toList_append, List.append_assoc] at hList
      have hSuf : (toString (a1 :: r1).length).toList ++ '_' ::
          (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList =
          (toString (a2 :: r2).length).toList ++ '_' ::
          (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList := by
        have h1 := List.append_cancel_left hList
        exact List.append_cancel_left (as := ['$', '$']) (by simpa [List.append_assoc] using h1)
      let F := Nat.max (tyListDepth (a1 :: r1)) (tyListDepth (a2 :: r2))
      have p1 := parseMangleInstSuffix_roundtrip (a1 :: r1) F (Nat.le_max_left _ _)
      have p2 := parseMangleInstSuffix_roundtrip (a2 :: r2) F (Nat.le_max_right _ _)
      rw [hSuf] at p1
      rw [p1] at p2
      exact Option.some.inj p2

/-- Predicate stating a character list contains no adjacent `"$$"` substring. -/
def NoDoubleDollar : List Char -> Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: rest => ¬(c1 = '$' ∧ c2 = '$') ∧ NoDoubleDollar (c2 :: rest)

private def splitFirstDoubleDollar : List Char -> Option (List Char × List Char)
  | [] => none
  | [_] => none
  | c1 :: c2 :: rest =>
    if c1 == '$' && c2 == '$' then some ([], rest)
    else
      match splitFirstDoubleDollar (c2 :: rest) with
      | some (pre, suf) => some (c1 :: pre, suf)
      | none => none

private theorem splitFirstDoubleDollar_none_of_noDD :
    ∀ (cs : List Char), NoDoubleDollar cs -> splitFirstDoubleDollar cs = none
  | [], _ => rfl
  | [_], _ => rfl
  | c1 :: c2 :: rest, ⟨hNe, hRest⟩ => by
    have hSub := splitFirstDoubleDollar_none_of_noDD (c2 :: rest) hRest
    have hCond : (c1 == '$' && c2 == '$') = false := by
      cases h1 : (c1 == '$')
      · rfl
      · cases h2 : (c2 == '$')
        · rfl
        · exfalso; exact hNe ⟨eq_of_beq h1, eq_of_beq h2⟩
    unfold splitFirstDoubleDollar
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, hSub]

private theorem splitFirstDoubleDollar_append_of_noDD :
    ∀ (cs suf : List Char), NoDoubleDollar cs -> cs.getLast? ≠ some '$' ->
    splitFirstDoubleDollar (cs ++ '$' :: '$' :: suf) = some (cs, suf)
  | [], suf, _, _ => rfl
  | [c], suf, _, hLast => by
    have hc : c ≠ '$' := fun h => hLast (by simp [h])
    have hCond : (c == '$' && '$' == '$') = false := by
      simp [beq_false_of_ne hc]
    simp only [List.singleton_append]
    unfold splitFirstDoubleDollar
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    rfl
  | c1 :: c2 :: rest, suf, ⟨hNe, hRest⟩, hLast => by
    have hLast' : (c2 :: rest).getLast? ≠ some '$' := by simpa [List.getLast?_cons_cons] using hLast
    have hSub := splitFirstDoubleDollar_append_of_noDD (c2 :: rest) suf hRest hLast'
    have hCond : (c1 == '$' && c2 == '$') = false := by
      cases h1 : (c1 == '$')
      · rfl
      · cases h2 : (c2 == '$')
        · rfl
        · exfalso; exact hNe ⟨eq_of_beq h1, eq_of_beq h2⟩
    simp only [List.cons_append]
    unfold splitFirstDoubleDollar
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    have hSub' : splitFirstDoubleDollar (c2 :: (rest ++ '$' :: '$' :: suf)) = some (c2 :: rest, suf) := by
      simpa [List.cons_append] using hSub
    rw [hSub']

/-- **Full Joint Injectivity of `mangleInst`:**
    Whenever `base1` and `base2` contain no `"$$"` and do not end with `'$'` (which holds for all
    `qualifyName` identifiers), `mangleInst base1 args1 = mangleInst base2 args2` implies BOTH
    `base1 = base2` AND `args1 = args2`. -/
theorem mangleInst_injective_full (base1 base2 : String) (args1 args2 : List Ty)
    (hNo1 : NoDoubleDollar base1.toList) (hEnd1 : base1.toList.getLast? ≠ some '$')
    (hNo2 : NoDoubleDollar base2.toList) (hEnd2 : base2.toList.getLast? ≠ some '$')
    (hEq : mangleInst base1 args1 = mangleInst base2 args2) :
    base1 = base2 ∧ args1 = args2 := by
  cases args1 with
  | nil =>
    cases args2 with
    | nil =>
      unfold mangleInst at hEq
      simp only [List.isEmpty_nil, ↓reduceIte] at hEq
      exact ⟨hEq, rfl⟩
    | cons a2 r2 =>
      unfold mangleInst at hEq
      simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true] at hEq
      have hList := congrArg String.toList hEq
      simp only [String.toList_append, List.append_assoc] at hList
      have hNone := splitFirstDoubleDollar_none_of_noDD base1.toList hNo1
      have hSome := splitFirstDoubleDollar_append_of_noDD base2.toList
        ((toString (a2 :: r2).length).toList ++ '_' :: (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList)
        hNo2 hEnd2
      rw [hList] at hNone
      have hEqList : base2.toList ++ '$' :: '$' :: ((toString (a2 :: r2).length).toList ++ '_' ::
          (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList) =
          base2.toList ++ ("$$".toList ++ ((toString (a2 :: r2).length).toList ++
          ("_".toList ++ (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList))) := rfl
      rw [← hEqList, hSome] at hNone
      cases hNone
  | cons a1 r1 =>
    cases args2 with
    | nil =>
      unfold mangleInst at hEq
      simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true] at hEq
      have hList := congrArg String.toList hEq.symm
      simp only [String.toList_append, List.append_assoc] at hList
      have hNone := splitFirstDoubleDollar_none_of_noDD base2.toList hNo2
      have hSome := splitFirstDoubleDollar_append_of_noDD base1.toList
        ((toString (a1 :: r1).length).toList ++ '_' :: (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList)
        hNo1 hEnd1
      rw [hList] at hNone
      have hEqList : base1.toList ++ '$' :: '$' :: ((toString (a1 :: r1).length).toList ++ '_' ::
          (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList) =
          base1.toList ++ ("$$".toList ++ ((toString (a1 :: r1).length).toList ++
          ("_".toList ++ (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList))) := rfl
      rw [← hEqList, hSome] at hNone
      cases hNone
    | cons a2 r2 =>
      unfold mangleInst at hEq
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hEq
      have hList := congrArg String.toList hEq
      simp only [String.toList_append, List.append_assoc] at hList
      have h1 := splitFirstDoubleDollar_append_of_noDD base1.toList
        ((toString (a1 :: r1).length).toList ++ '_' :: (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList)
        hNo1 hEnd1
      have h2 := splitFirstDoubleDollar_append_of_noDD base2.toList
        ((toString (a2 :: r2).length).toList ++ '_' :: (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList)
        hNo2 hEnd2
      have hNorm1 : base1.toList ++ '$' :: '$' :: ((toString (a1 :: r1).length).toList ++ '_' ::
          (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList) =
          base1.toList ++ ("$$".toList ++ ((toString (a1 :: r1).length).toList ++
          ("_".toList ++ (String.intercalate "_" ((a1 :: r1).map mangleTy)).toList))) := rfl
      have hNorm2 : base2.toList ++ '$' :: '$' :: ((toString (a2 :: r2).length).toList ++ '_' ::
          (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList) =
          base2.toList ++ ("$$".toList ++ ((toString (a2 :: r2).length).toList ++
          ("_".toList ++ (String.intercalate "_" ((a2 :: r2).map mangleTy)).toList))) := rfl
      rw [hNorm1, hList, ← hNorm2, h2] at h1
      injection h1 with hPair
      have hBaseList : base1.toList = base2.toList := (Prod.mk.inj hPair).1.symm
      have hBaseEq : base1 = base2 := String.toList_injective hBaseList
      subst hBaseEq
      have hArgs := mangleInst_injective_args base1 (a1 :: r1) (a2 :: r2) (by
        unfold mangleInst
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact hEq)
      exact ⟨rfl, hArgs⟩

/-! ### 8. Complete `chooseAdtRepr` Classification & Fail-Closed Depth Guards -/

theorem chooseAdtRepr_multi_ctor_unboxedTagged (isLinear : Bool) (monoName : String)
    (c1 c2 : MonoCtor) (rest : List MonoCtor)
    (hHasField : ∃ c ∈ (c1 :: c2 :: rest), c.fields ≠ []) :
    chooseAdtRepr isLinear monoName (c1 :: c2 :: rest) = .unboxedTagged := by
  unfold chooseAdtRepr
  have hNotAll : (c1 :: c2 :: rest).all (fun c => c.fields.isEmpty) = false := by
    apply List.all_eq_false.mpr
    rcases hHasField with ⟨c, hMem, hNe⟩
    refine ⟨c, hMem, ?_⟩
    cases hfs : c.fields with
    | nil => exact absurd hfs hNe
    | cons _ _ => simp
  simp [hNotAll]

theorem chooseAdtRepr_multi_field_unboxedTagged (isLinear : Bool) (monoName : String)
    (single : MonoCtor) (f1 f2 : Ty) (fs : List Ty)
    (hFields : single.fields = f1 :: f2 :: fs) :
    chooseAdtRepr isLinear monoName [single] = .unboxedTagged := by
  unfold chooseAdtRepr
  simp [hFields]

theorem chooseAdtRepr_linear_nonempty_unboxedTagged (monoName : String) (mctors : List MonoCtor)
    (hHasField : ∃ c ∈ mctors, c.fields ≠ []) :
    chooseAdtRepr true monoName mctors = .unboxedTagged := by
  unfold chooseAdtRepr
  have hNotAll : mctors.all (fun c => c.fields.isEmpty) = false := by
    apply List.all_eq_false.mpr
    rcases hHasField with ⟨c, hMem, hNe⟩
    refine ⟨c, hMem, ?_⟩
    cases hfs : c.fields with
    | nil => exact absurd hfs hNe
    | cons _ _ => simp
  simp only [hNotAll, Bool.false_eq_true, ↓reduceIte]
  cases mctors with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      cases hfs : c.fields with
      | nil => simp [hfs]
      | cons f fs => cases fs <;> simp [hfs]

theorem chooseAdtRepr_recursive_unboxedTagged (isLinear : Bool) (monoName : String)
    (c : MonoCtor) (inner : Ty)
    (hFields : c.fields = [inner])
    (hRec : tyMentionsAdt monoName inner = true) :
    chooseAdtRepr isLinear monoName [c] = .unboxedTagged := by
  unfold chooseAdtRepr
  simp [hFields, hRec]

theorem resolveConcreteTy_fuel_zero_fails (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (sp : Span) (t : InferTy) (st : MonoState) (useSubst : Bool) :
    ∃ err, resolveConcreteTy 0 pctx fnSubst tyMap sp t st useSubst = .error err :=
  ⟨_, rfl⟩

theorem lowerExpr_fuel_zero_fails (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (e : TExpr) (st : MonoState) :
    ∃ err, lowerExpr 0 pctx fnSubst tyMap env e st = .error err :=
  ⟨_, rfl⟩

theorem synthesizeEqExpr_fuel_zero_fails (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (lhs rhs : Atom) (st : MonoState) :
    ∃ err, synthesizeEqExpr 0 pctx sp ty lhs rhs st = .error err :=
  ⟨_, rfl⟩

theorem synthesizeCompareExpr_fuel_zero_fails (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (lhs rhs : Atom) (st : MonoState) :
    ∃ err, synthesizeCompareExpr 0 pctx sp ty lhs rhs st = .error err :=
  ⟨_, rfl⟩

theorem synthesizeHashExpr_fuel_zero_fails (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (arg : Atom) (st : MonoState) :
    ∃ err, synthesizeHashExpr 0 pctx sp ty arg st = .error err :=
  ⟨_, rfl⟩

theorem synthesizeDebugExpr_fuel_zero_fails (pctx : ProgramCtx) (sp : Span)
    (ty : Ty) (arg : Atom) (st : MonoState) :
    ∃ err, synthesizeDebugExpr 0 pctx sp ty arg st = .error err :=
  ⟨_, rfl⟩

/-! ### 9. Complete Stage 2–7 `Eq`, `Ord`, and `Hash` Soundness -/

/-- All 19 Stage 1–7 primitive scalar/string/handle `Ty` forms that unconditionally satisfy `Eq`. -/
def IsStage2_7EqPrim : Ty -> Prop
  | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
  | .vec2 | .vec3 | .vec4 | .bool | .char | .string | .strSlice | .unit
  | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => True
  | _ => False

theorem checkConcreteEq_accepts_primitives (pctx : ProgramCtx) (sp : Span) (t : Ty) (st : MonoState)
    (hPrim : IsStage2_7EqPrim t) :
    checkConcreteEq pctx sp t st = .ok () := by
  cases t <;> first | exact False.elim hPrim | rfl

/-- All 15 non-`Eq`/non-`Hash` heap container, IO/concurrency capability, and function `Ty` forms. -/
def IsNonEqContainerOrCap : Ty -> Prop
  | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .gcArena _
  | .console | .file | .scope
  | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
  | .fn _ _ => True
  | _ => False

theorem checkConcreteEq_rejects_non_eq (pctx : ProgramCtx) (sp : Span) (t : Ty) (st : MonoState)
    (hBad : IsNonEqContainerOrCap t) :
    ∃ err, checkConcreteEq pctx sp t st = .error err := by
  cases t <;> first | exact False.elim hBad | exact ⟨_, rfl⟩

theorem synthesizeEqExpr_rejects_non_eq (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (t : Ty) (lhs rhs : Atom) (st : MonoState)
    (hBad : IsNonEqContainerOrCap t) :
    ∃ err, synthesizeEqExpr (fuel + 1) pctx sp t lhs rhs st = .error err := by
  cases t <;> first | exact False.elim hBad | exact ⟨_, rfl⟩

/-- All 18 non-`Ord` types: all 15 non-`Eq` containers/capabilities/functions plus `Vec2`/`Vec3`/`Vec4`. -/
def IsNonOrdTy (t : Ty) : Prop :=
  IsNonEqContainerOrCap t ∨ t = .vec2 ∨ t = .vec3 ∨ t = .vec4

theorem synthesizeCompareExpr_rejects_non_ord (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (t : Ty) (lhs rhs : Atom) (st : MonoState)
    (hBad : IsNonOrdTy t) :
    ∃ err, synthesizeCompareExpr (fuel + 1) pctx sp t lhs rhs st = .error err := by
  unfold synthesizeCompareExpr
  simp only [bind, Except.bind]
  split
  · exact ⟨_, rfl⟩
  · rename_i p _
    rcases p with ⟨ordTy, st0⟩
    simp only
    rcases hBad with hCap | rfl | rfl | rfl
    · cases t <;> first | exact False.elim hCap | exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem synthesizeHashExpr_rejects_non_hash (fuel : Nat) (pctx : ProgramCtx) (sp : Span)
    (t : Ty) (arg : Atom) (st : MonoState)
    (hBad : IsNonEqContainerOrCap t) :
    ∃ err, synthesizeHashExpr (fuel + 1) pctx sp t arg st = .error err := by
  cases t <;> first | exact False.elim hBad | exact ⟨_, rfl⟩

/-! ### 10. Stage 2–7 Surface-to-Core Direct Operational Simulation -/

theorem lowerExpr_int32Lit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (n : Int) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.int32Lit n sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.int32 n) := by
  refine ⟨.atom (.int32Lit n), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_uint32Lit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (n : Nat) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.uint32Lit n sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.uint32 n) := by
  refine ⟨.atom (.uint32Lit n), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_uint64Lit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (n : Nat) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.uint64Lit n sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.uint64 n) := by
  refine ⟨.atom (.uint64Lit n), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_byteLit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (n : Nat) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.byteLit n sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.byte n) := by
  refine ⟨.atom (.byteLit n), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerExpr_float32Lit_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (env : RenameEnv) (f : Float32) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (b : Nat) :
    ∃ ce st', lowerExpr (fuel + 1) pctx fnSubst tyMap env (.float32Lit f sp) st = .ok (ce, st') ∧
              evalExpr (b + 1) prog ids venv ce = .ok ids (.float32 f) := by
  refine ⟨.atom (.float32Lit f), st, ?_, rfl⟩
  unfold lowerExpr; rfl

theorem lowerBuiltinCall_intWrapAdd_i64_eval (pctx : ProgramCtx) (a b : Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (va vb : Int) (fuel : Nat)
    (ha : evalAtom venv a = .ok (.int va)) (hb : evalAtom venv b = .ok (.int vb)) :
    ∃ ce, lowerBuiltinCall pctx (.intWrapAdd .i64) [a, b] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = .ok ids (.int (Int64.ofInt va + Int64.ofInt vb).toInt) := by
  refine ⟨.binary (.intWrapAdd .i64) a b retTy, rfl, ?_⟩
  simp [evalExpr, EvalResult.withIds, ha, hb, evalBinary]

theorem lowerBuiltinCall_vec2New_eval (pctx : ProgramCtx) (ax ay : Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (x y : Float32) (fuel : Nat)
    (hx : evalAtom venv ax = .ok (.float32 x)) (hy : evalAtom venv ay = .ok (.float32 y)) :
    ∃ ce, lowerBuiltinCall pctx (.vecNew 2) [ax, ay] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = (checkFiniteVec2 x y).withIds ids := by
  refine ⟨.primCall (.vecNew 2) [ax, ay] retTy, rfl, ?_⟩
  simp [evalExpr, EvalResult.withIds, evalAtoms, hx, hy, evalPrimCall]

theorem lowerBuiltinCall_sliceLen_eval (pctx : ProgramCtx) (s : Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (es : List Val) (fuel : Nat)
    (hs : evalAtom venv s = .ok (.slice es)) :
    ∃ ce, lowerBuiltinCall pctx .sliceLen [s] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = (liftIntResult (checkedI64 (Int.ofNat es.length))).withIds ids := by
  refine ⟨.unary .sliceLen s .int, rfl, ?_⟩
  simp [evalExpr, EvalResult.withIds, ContainerIds.advance, hs, evalUnary]

theorem lowerBuiltinCall_strSliceLen_eval (pctx : ProgramCtx) (s : Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (sv : String) (fuel : Nat)
    (hs : evalAtom venv s = .ok (.strSlice sv)) :
    ∃ ce, lowerBuiltinCall pctx .strSliceLen [s] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = (liftIntResult (checkedI64 (Int.ofNat sv.toUTF8.size))).withIds ids := by
  refine ⟨.unary .strSliceLen s .int, rfl, ?_⟩
  simp [evalExpr, EvalResult.withIds, ContainerIds.advance, hs, evalUnary]

theorem lowerBuiltinCall_slotMapNew_eval (pctx : ProgramCtx) (u : Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv) (fuel : Nat)
    (hu : evalAtom venv u = .ok .unit) (hAvail : ids.slot < u64Max) :
    ∃ ce, lowerBuiltinCall pctx .slotMapNew [u] retTy sp st = .ok (ce, st) ∧
      evalExpr (fuel + 1) prog ids venv ce =
        .ok { ids with slot := ids.slot + 1 } (.slotMap ids.slot [] [] 0) := by
  refine ⟨.unary .slotMapNew u retTy, rfl, ?_⟩
  simp [evalExpr, hu, ContainerIds.advance, Nat.not_le_of_gt hAvail, evalUnary, EvalResult.withIds]

theorem lowerBuiltinCall_slotMapLen_eval (pctx : ProgramCtx) (sm : Atom) (retTy : Ty)
    (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv)
    (uid : Int) (slots : List (Int × Option Val)) (free : List Nat) (liveLen : Nat) (fuel : Nat)
    (hsm : evalAtom venv sm = .ok (.slotMap uid slots free liveLen)) :
    ∃ ce, lowerBuiltinCall pctx .slotMapLen [sm] retTy sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = (liftIntResult (checkedI64 (Int.ofNat liveLen))).withIds ids := by
  refine ⟨.unary .slotMapLen sm .int, rfl, ?_⟩
  simp [evalExpr, EvalResult.withIds, ContainerIds.advance, hsm, evalUnary]

theorem lowerBuiltinCall_arraySwap_inBounds_eval (pctx : ProgramCtx) (arr ai aj : Atom)
    (elemTy : Ty) (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv)
    (es : List Val) (i j : Nat) (vi vj : Val) (fuel : Nat)
    (harr : evalAtom venv arr = .ok (.array es))
    (hi : evalAtom venv ai = .ok (.int (Int.ofNat i)))
    (hj : evalAtom venv aj = .ok (.int (Int.ofNat j)))
    (hiLt : i < es.length) (hjLt : j < es.length)
    (hvi : es[i]? = some vi) (hvj : es[j]? = some vj) :
    ∃ ce, lowerBuiltinCall pctx .arraySwap [arr, ai, aj] (.array elemTy) sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = .ok ids (.array ((es.set i vj).set j vi)) := by
  refine ⟨.arraySwap arr ai aj elemTy, rfl, ?_⟩
  have hCond : (decide (Int.ofNat i < 0) || decide (Int.ofNat i ≥ Int.ofNat es.length) ||
      decide (Int.ofNat j < 0) || decide (Int.ofNat j ≥ Int.ofNat es.length)) = false := by
    simp only [Int.ofNat_eq_natCast]
    have h1 : decide ((i : Int) < 0) = false := decide_eq_false (by omega)
    have h2 : decide ((i : Int) ≥ (es.length : Int)) = false := decide_eq_false (by omega)
    have h3 : decide ((j : Int) < 0) = false := decide_eq_false (by omega)
    have h4 : decide ((j : Int) ≥ (es.length : Int)) = false := decide_eq_false (by omega)
    simp only [h1, h2, h3, h4, Bool.or_self]
  simp only [evalExpr, harr, hi, hj, hCond, Bool.false_eq_true, ↓reduceIte]
  change (match es[i]?, es[j]? with
    | some vi, some vj => StepResult.ok ids (.array ((es.set i vj).set j vi))
    | _, _ => StepResult.trap .indexOutOfBounds) = _
  rw [hvi, hvj]

theorem lowerBuiltinCall_arraySwap_oob_trap (pctx : ProgramCtx) (arr ai aj : Atom)
    (elemTy : Ty) (sp : Span) (st : MonoState) (prog : CoreProgram) (venv : ValEnv)
    (es : List Val) (i j : Int) (fuel : Nat)
    (harr : evalAtom venv arr = .ok (.array es))
    (hi : evalAtom venv ai = .ok (.int i))
    (hj : evalAtom venv aj = .ok (.int j))
    (hOob : i < 0 ∨ i ≥ Int.ofNat es.length ∨ j < 0 ∨ j ≥ Int.ofNat es.length) :
    ∃ ce, lowerBuiltinCall pctx .arraySwap [arr, ai, aj] (.array elemTy) sp st = .ok (ce, st) ∧
          evalExpr (fuel + 1) prog ids venv ce = .trap .indexOutOfBounds := by
  refine ⟨.arraySwap arr ai aj elemTy, rfl, ?_⟩
  have hCond : (decide (i < 0) || decide (i ≥ Int.ofNat es.length) ||
      decide (j < 0) || decide (j ≥ Int.ofNat es.length)) = true := by
    rcases hOob with h | h | h | h
    · simp only [decide_eq_true h, Bool.true_or]
    · simp only [decide_eq_true h, Bool.or_true, Bool.true_or]
    · simp only [decide_eq_true h, Bool.or_true, Bool.true_or]
    · simp only [decide_eq_true h, Bool.or_true]
  simp only [evalExpr, harr, hi, hj, hCond, ↓reduceIte]

/-! ### Vector component updates -/

private theorem freshVec_injective {a b : Nat} (h : s!"_vc_{a}" = s!"_vc_{b}") : a = b := by
  have hNum : (toString a).toList = (toString b).toList := by
    have hList := congrArg String.toList h
    simpa [String.toList_append, toString] using hList
  have ha := parseMangleNat_toString a '_' [] rfl
  rw [hNum, parseMangleNat_toString b '_' [] rfl] at ha
  exact (Prod.mk.inj ha).1.symm

/-- `a` uses none of the temporaries that `lowerVecUpdate` will allocate from `n` on. -/
def NoFreshVec (n : Nat) (a : Atom) : Prop :=
  AtomVars (fun s => ∀ m, n ≤ m → s ≠ s!"_vc_{m}") a

private theorem NoFreshVec.succ {n : Nat} {a : Atom} (h : NoFreshVec n a) : NoFreshVec (n + 1) a := by
  cases a <;> first | trivial | exact fun m hm => h m (Nat.le_of_succ_le hm)

private theorem NoFreshVec.evalAtom_cons {n : Nat} {a : Atom} (h : NoFreshVec n a) (v : Val) (env : ValEnv) :
    evalAtom ((s!"_vc_{n}", v) :: env) a = evalAtom env a := by
  cases a <;> try rfl
  rename_i name ty
  have hNe : (s!"_vc_{n}" == name) = false := beq_false_of_ne (Ne.symm (h n (Nat.le_refl n)))
  simp only [evalAtom, lookupVal, hNe]
  rfl

private theorem evalAtoms_snoc (env : ValEnv) (a : Atom) (v : Val) (ha : evalAtom env a = .ok v) :
    ∀ (as : List Atom) (acc vals : List Val), evalAtoms env as acc = .ok vals →
      evalAtoms env (as ++ [a]) acc = .ok (vals ++ [v]) := by
  intro as
  induction as with
  | nil => intro acc vals h; simp only [evalAtoms, Except.ok.injEq] at h; simp [evalAtoms, ha, ← h]
  | cons b rest ih =>
    intro acc vals h
    simp only [List.cons_append, evalAtoms] at h ⊢
    cases hb : evalAtom env b <;> simp only [hb] at h ⊢ <;> first | exact ih _ _ h | cases h

private theorem evalAtoms_cons_fresh {n : Nat} (v : Val) (env : ValEnv) :
    ∀ (as : List Atom) (acc : List Val), (∀ a ∈ as, NoFreshVec n a) →
      evalAtoms ((s!"_vc_{n}", v) :: env) as acc = evalAtoms env as acc := by
  intro as
  induction as with
  | nil => intro acc _; rfl
  | cons b rest ih =>
    intro acc h
    simp only [evalAtoms, (h b (by simp)).evalAtom_cons v env]
    cases evalAtom env b <;> first | rfl | exact ih _ (fun a ha => h a (by simp [ha]))

/-- `lowerVecUpdate` builds the vector from `new` at `idx` and the old components everywhere else. -/
theorem lowerVecUpdate_eval (prog : CoreProgram) (dim idx : Nat) (vec val : Atom) (v new : Val) (comp : Nat → Val) :
    ∀ (todo : List Nat) (done : List Atom) (st : MonoState) (env : ValEnv) (vals : List Val),
      (∀ i ∈ todo, evalUnary (.vecProj dim i) v .float32 ids = .ok (comp i)) →
      evalAtom env vec = .ok v → evalAtom env val = .ok new →
      NoFreshVec st.nextTemp vec → NoFreshVec st.nextTemp val → (∀ a ∈ done, NoFreshVec st.nextTemp a) →
      evalAtoms env done.reverse [] = .ok vals →
      ∃ b step, evalExpr (b + 1) prog ids env (lowerVecUpdate dim idx vec val todo done st).1 =
        evalPrimCall prog step ids (.vecNew dim) (vals ++ todo.map fun i => if i == idx then new else comp i) vec.ty := by
  intro todo
  induction todo with
  | nil =>
    intro done st env vals _ _ _ _ _ _ hDone
    exact ⟨0, evalExpr 0 prog, by simp [lowerVecUpdate, evalExpr, hDone]⟩
  | cons i rest ih =>
    intro done st env vals hProj hVec hVal hfVec hfVal hfDone hDone
    have hProj' : ∀ j ∈ rest, evalUnary (.vecProj dim j) v .float32 ids = .ok (comp j) := fun j hj => hProj j (by simp [hj])
    unfold lowerVecUpdate
    cases hi : i == idx with
    | true =>
      simp only [↓reduceIte, List.map_cons, hi]
      obtain ⟨b, step, h⟩ := ih (val :: done) st env (vals ++ [new]) hProj' hVec hVal hfVec hfVal
        (List.forall_mem_cons.mpr ⟨hfVal, hfDone⟩)
        (by rw [List.reverse_cons]; exact evalAtoms_snoc env val new hVal _ _ _ hDone)
      exact ⟨b, step, by rw [h]; simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, hi, freshName]
      let name := s!"_vc_{st.nextTemp}"
      have hNew : NoFreshVec (st.nextTemp + 1) (.var name .float32) := by
        intro m hm hEq
        have := freshVec_injective hEq
        omega
      have hLook : evalAtom ((name, comp i) :: env) (.var name .float32) = .ok (comp i) := by
        simp [evalAtom, lookupVal]
      obtain ⟨b, step, h⟩ := ih (.var name .float32 :: done) { st with nextTemp := st.nextTemp + 1 }
        ((name, comp i) :: env) (vals ++ [comp i]) hProj'
        (by rw [hfVec.evalAtom_cons]; exact hVec) (by rw [hfVal.evalAtom_cons]; exact hVal) hfVec.succ hfVal.succ
        (List.forall_mem_cons.mpr ⟨hNew, fun a ha => (hfDone a ha).succ⟩)
        (by
          rw [List.reverse_cons]
          refine evalAtoms_snoc _ _ _ hLook _ _ _ ?_
          rw [evalAtoms_cons_fresh _ _ _ _ (fun a ha => hfDone a (List.mem_reverse.mp ha))]
          exact hDone)
      have hName : toString "_vc" ++ toString "_" ++ toString st.nextTemp = name := by simp [name]; rfl
      have hRhs : evalExpr (b + 1) prog ids env (.unary (.vecProj dim i) vec .float32) = .ok ids (comp i) := by
        simp [evalExpr, EvalResult.withIds, ContainerIds.advance, hVec, hProj i (by simp)]
      refine ⟨b + 1, step, ?_⟩
      rw [evalExpr, hRhs]
      dsimp only
      rw [hName, h, List.append_assoc]
      rfl

/-- The vector with these components. -/
def vecOf : List Float32 → Option Val
  | [x, y] => some (.vec2 x y)
  | [x, y, z] => some (.vec3 x y z)
  | [x, y, z, w] => some (.vec4 x y z w)
  | _ => none

/-- **Vector Component Update Semantic Preservation (`lowerSingleRecordUpdate_vec_preserves_eval`):**
    Lowering `{ v | x = new }` evaluates to the vector with that component replaced and every other
    component unchanged. It cannot trap: all components of a vector are finite, and so is `new`. -/
theorem lowerSingleRecordUpdate_vec_preserves_eval (fuel : Nat) (pctx : ProgramCtx) (fnSubst : Subst)
    (tyMap : List (Nat × Ty)) (vec val : Atom) (step : ResolvedFieldStep) (sp : Span) (st : MonoState)
    (prog : CoreProgram) (venv : ValEnv) (comps : List Float32) (v : Val) (new : Float32)
    (hDim : vecDim? step.recName = some comps.length) (hIdx : step.fieldIdx < comps.length)
    (hOf : vecOf comps = some v) (hVec : evalAtom venv vec = .ok v) (hVal : evalAtom venv val = .ok (.float32 new))
    (hFin : ∀ c ∈ new :: comps, c.isNaN = false ∧ c.isInf = false)
    (hFreshVec : NoFreshVec st.nextTemp vec) (hFreshVal : NoFreshVec st.nextTemp val) :
    ∃ ce st' b v',
      lowerSingleRecordUpdate (fuel + 1) pctx fnSubst tyMap vec [step] val sp st = .ok (ce, st') ∧
      evalExpr b prog ids venv ce = .ok ids v' ∧ vecOf (comps.set step.fieldIdx new) = some v' := by
  have hProj : ∀ i ∈ List.range comps.length,
      evalUnary (.vecProj comps.length i) v .float32 ids = .ok (.float32 (comps.getD i 0)) := by
    intro i hi
    have hi := List.mem_range.mp hi
    unfold vecOf at hOf
    split at hOf <;> cases hOf <;> simp only [List.length_cons, List.length_nil] at hi ⊢
    · match i, hi with | 0, _ | 1, _ => rfl
    · match i, hi with | 0, _ | 1, _ | 2, _ => rfl
    · match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  obtain ⟨b, evalStep, h⟩ := lowerVecUpdate_eval prog comps.length step.fieldIdx vec val v (.float32 new)
    (fun i => .float32 (comps.getD i 0)) (List.range comps.length) [] st venv [] hProj hVec hVal hFreshVec hFreshVal
    (by simp) rfl
  have hLower : lowerSingleRecordUpdate (fuel + 1) pctx fnSubst tyMap vec [step] val sp st =
      .ok (lowerVecUpdate comps.length step.fieldIdx vec val (List.range comps.length) [] st) := by
    unfold lowerSingleRecordUpdate
    simp only [hDim]
    rfl
  suffices hRes : ∃ v', evalPrimCall prog evalStep ids (.vecNew comps.length)
      ((List.range comps.length).map fun i => if i == step.fieldIdx then .float32 new else .float32 (comps.getD i 0)) vec.ty = .ok ids v' ∧
      vecOf (comps.set step.fieldIdx new) = some v' by
    obtain ⟨v', hEval, hOf'⟩ := hRes
    exact ⟨_, _, b + 1, v', hLower, by rw [h]; simpa using hEval, hOf'⟩
  generalize step.fieldIdx = idx at hIdx ⊢
  unfold vecOf at hOf
  split at hOf <;> cases hOf <;> simp only [List.length_cons, List.length_nil] at hIdx ⊢
  · match idx, hIdx with
    | 0, _ | 1, _ => simp_all [EvalResult.withIds, List.range, List.range.loop, evalPrimCall, checkFiniteVec2, vecOf]
  · match idx, hIdx with
    | 0, _ | 1, _ | 2, _ => simp_all [EvalResult.withIds, List.range, List.range.loop, evalPrimCall, checkFiniteVec3, vecOf]
  · match idx, hIdx with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp_all [EvalResult.withIds, List.range, List.range.loop, evalPrimCall, checkFiniteVec4, vecOf]

end Xylem.Core
