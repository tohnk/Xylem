import Xylem.Core.DropReuse
import Xylem.Proofs.Core.Eval

namespace Xylem.Core

/-!
CompCert-Style Extrinsic Lean 4 Semantic Preservation & Safety Proofs for Deterministic Drop Insertion
(`Xylem/Core/DropReuse.lean` against `Xylem/Core/Eval.lean`):
- `tyNeedsDrop_borrow_false`, `tyNeedsDrop_scalars_and_io_false`: read-only borrows, scalars,
  and linear IO handles (`Console`, `File`) are NEVER implicitly dropped.
- `wrapDropsAtExit_ty`: drop wrapping preserves expression types.
- `insertDropsExpr_div_never_ok`: dead-code elimination on `div = true` only drops unreachable code.
- `evalExpr_emitDropChain_preserves` & `evalExpr_wrapDropsAtExit_preserves`: scope/branch drop chains
  preserve exact operational semantics (`EvalResult`).
- `insertProgramDrops_preserves_eval` & `insertProgramDrops_preserves_evalMain`: **Full CompCert-style
  program-level semantic preservation** (including recursion, closures, `letVal`, `caseBool`, `caseInt`,
  and runtime traps) for `insertProgramDrops`!
-/

/-! ### 1. Borrow, Scalar, and Linear IO Non-Drop Safety -/

theorem tyNeedsDrop_borrow_false (adts : List MonoAdt) (inner : Ty) :
    tyNeedsDrop adts (.borrow inner) = false := rfl

theorem tyNeedsDrop_scalars_and_io_false (adts : List MonoAdt) (t : Ty)
    (h : t = .int ∨ t = .byte ∨ t = .float ∨ t = .bool ∨ t = .char ∨ t = .unit ∨ t = .console ∨ t = .file) :
    tyNeedsDrop adts t = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### 2. Type Preservation of `emitDropChain` and `wrapDropsAtExit` -/

theorem emitDropChain_ty (drops : LiveSet) (k : CoreExpr) (uid : Nat) :
    (emitDropChain drops k uid).1.ty = k.ty := by
  induction drops generalizing k uid with
  | nil => rfl
  | cons d rest ih =>
    rcases d with ⟨n, t⟩
    unfold emitDropChain
    simp only [List.foldl_cons]
    have := ih (.letVal s!"_drp_{uid}" .unit (.dropVal (.var n t) t) k) (uid + 1)
    simpa [emitDropChain, CoreExpr.ty] using this

theorem wrapDropsAtExit_ty (drops : LiveSet) (expr : CoreExpr) (uid : Nat) :
    (wrapDropsAtExit drops expr uid).1.ty = expr.ty := by
  unfold wrapDropsAtExit
  split
  · rfl
  · split
    · simpa using emitDropChain_ty drops.reverse (.atom _) uid
    · simp only [CoreExpr.ty]
      have hty := emitDropChain_ty drops.reverse (.atom (.var s!"_ret_{uid}" expr.ty)) (uid + 1)
      simpa [CoreExpr.ty, Atom.ty] using hty

/-! ### 3. Reserved Drop-Variable Separation & Drop-Chain Operational Preservation -/

def isDrpName (s : String) : Prop := ∃ id : Nat, s = s!"_drp_{id}"
def isRetName (s : String) : Prop := ∃ id : Nat, s = s!"_ret_{id}"
def notDrpName (s : String) : Prop := ¬isDrpName s
def notDropName (s : String) : Prop := ¬isDrpName s ∧ ¬isRetName s

private theorem drp_is_drp (id : Nat) : isDrpName s!"_drp_{id}" := ⟨id, rfl⟩

@[simp] theorem insertDropsExpr_zero (prog : CoreProgram) (liveIn : LiveSet) (uid : Nat) (e : CoreExpr) :
    (insertDropsExpr 0 prog liveIn uid e).1 = e := by
  unfold insertDropsExpr; rfl

private theorem ret_not_drp (id : Nat) : notDrpName s!"_ret_{id}" := by
  intro ⟨id2, hEq⟩
  have hChars : (s!"_ret_{id}").toList = (s!"_drp_{id2}").toList := congrArg String.toList hEq
  have h1 : (s!"_ret_{id}").toList = '_' :: 'r' :: 'e' :: 't' :: '_' :: (toString id).toList := by
    change ("_ret_" ++ toString id).toList = _
    rw [String.toList_append]; rfl
  have h2 : (s!"_drp_{id2}").toList = '_' :: 'd' :: 'r' :: 'p' :: '_' :: (toString id2).toList := by
    change ("_drp_" ++ toString id2).toList = _
    rw [String.toList_append]; rfl
  rw [h1, h2] at hChars
  injection hChars with _ hTail
  injection hTail with hCharEq _
  cases hCharEq

/-- Executing `emitDropChain drops k uid` runs `drops.length` no-op `.dropVal` bindings
    (each named `_drp_*`) and then evaluates `k` under an environment agreeing with `env`
    on every non-`_drp_*` variable. -/
theorem evalExpr_emitDropChain_preserves (drops : LiveSet) (prog : CoreProgram)
    (k : CoreExpr) (uid : Nat) (b : Nat) (env : ValEnv) (res : EvalResult)
    (hK : ∀ env', EnvEquiv notDrpName env env' → evalExpr (b + 1) prog env' k = res) :
    evalExpr (b + 1 + drops.length) prog env (emitDropChain drops k uid).1 = res := by
  induction drops generalizing k uid b env with
  | nil =>
    simp only [emitDropChain, List.foldl_nil, List.length_nil, Nat.add_zero]
    exact hK env (EnvEquiv.refl notDrpName env)
  | cons d rest ih =>
    rcases d with ⟨n, t⟩
    unfold emitDropChain
    simp only [List.foldl_cons, List.length_cons]
    have hEqLen : b + 1 + (rest.length + 1) = (b + 1) + 1 + rest.length := by omega
    rw [hEqLen]
    apply ih (.letVal s!"_drp_{uid}" .unit (.dropVal (.var n t) t) k) (uid + 1) (b + 1) env
    intro env' hEquiv
    simp only [evalExpr]
    have hDropNotDrp : ¬notDrpName s!"_drp_{uid}" := fun h => h (drp_is_drp uid)
    have hEquiv2 : EnvEquiv notDrpName env ((s!"_drp_{uid}", .unit) :: env') :=
      hEquiv.cons_ignored_right hDropNotDrp .unit
    exact hK _ hEquiv2

/-- **Operational Preservation of `wrapDropsAtExit`:**
    Wrapping any expression `expr` (whose variable atoms avoid `_drp_*`) with `wrapDropsAtExit`
    preserves its exact `EvalResult` (whether `.ok v`, `.trap r`, or `.internalError m`). -/
theorem evalExpr_wrapDropsAtExit_preserves (drops : LiveSet) (prog : CoreProgram)
    (expr : CoreExpr) (uid : Nat) (b : Nat) (env : ValEnv) (res : EvalResult)
    (hNe : res ≠ .outOfSteps)
    (hAtomSafe : ∀ a, expr = .atom a → AtomVars notDrpName a)
    (hEval : evalExpr b prog env expr = res) :
    evalExpr (b + drops.length + 2) prog env (wrapDropsAtExit drops expr uid).1 = res := by
  unfold wrapDropsAtExit
  split
  · exact evalExpr_budget_monotone (by omega) hNe hEval
  · split
    · rename_i a
      have haSafe : AtomVars notDrpName a := hAtomSafe a rfl
      have hLen : b + drops.length + 2 = (b + 1) + 1 + drops.reverse.length := by
        simp; omega
      rw [hLen]
      apply evalExpr_emitDropChain_preserves drops.reverse prog (.atom a) uid (b + 1) env res
      intro env' hEquiv
      cases b with
      | zero => simp [evalExpr] at hEval; exact absurd hEval.symm hNe
      | succ b' =>
        simp only [evalExpr] at hEval ⊢
        rw [← evalAtom_envEquiv hEquiv haSafe]
        exact hEval
    · have hRev : drops.reverse.length = drops.length := List.length_reverse
      have hStep : b + drops.length + 2 = (b + drops.length + 1) + 1 := by omega
      rw [hStep]
      change evalExpr ((b + drops.length + 1) + 1) prog env
        (.letVal s!"_ret_{uid}" expr.ty expr (emitDropChain drops.reverse (.atom (.var s!"_ret_{uid}" expr.ty)) (uid + 1)).1) = res
      rw [evalExpr]
      have hEvalB : evalExpr (b + drops.length + 1) prog env expr = res :=
        evalExpr_budget_monotone (b1 := b) (b2 := b + drops.length + 1) (by omega) hNe hEval
      rw [hEvalB]
      cases res with
      | trap _ | internalError _ => rfl
      | outOfSteps => exact absurd rfl hNe
      | ok v =>
        have hLen : b + drops.length + 1 = b + 1 + drops.reverse.length := by omega
        rw [hLen]
        apply evalExpr_emitDropChain_preserves drops.reverse prog
          (.atom (.var s!"_ret_{uid}" expr.ty)) (uid + 1) b ((s!"_ret_{uid}", v) :: env) (.ok v)
        intro env' hEquiv
        simp only [evalExpr, evalAtom]
        have hLookup : lookupVal s!"_ret_{uid}" env' =
            lookupVal s!"_ret_{uid}" ((s!"_ret_{uid}", v) :: env) :=
          (hEquiv s!"_ret_{uid}" (ret_not_drp uid)).symm
        rw [hLookup]
        simp [lookupVal]

/-! ### 4. Divergence-Flag Soundness (Dead-Code Elimination in `letVal` Is Always Unreachable) -/

private theorem insertDropsBranches_allDiv_implies_findIntBranch_div
    {fuel' : Nat} {prog : CoreProgram} {liveIn : LiveSet} {uid : Nat}
    {brs : List (Int × CoreExpr)} {n : Int} {br : CoreExpr}
    (hEmpty : ((insertDropsBranches fuel' prog liveIn uid brs).1.filterMap
                (fun (_, _, l, d) => if d then none else some l)) = [])
    (hFind : findIntBranch n brs = some br) :
    ∃ u, (insertDropsExpr fuel' prog liveIn u br).2.2.1 = true := by
  induction brs generalizing uid with
  | nil => simp [findIntBranch] at hFind
  | cons kv rest ih =>
    rcases kv with ⟨k, e⟩
    unfold insertDropsBranches at hEmpty
    dsimp only at hEmpty
    generalize h1 : insertDropsExpr fuel' prog liveIn uid e = r1 at hEmpty
    rcases r1 with ⟨e', l1, d1, u1⟩
    dsimp only at hEmpty
    cases hd1 : d1 with
    | false =>
      simp [hd1] at hEmpty
    | true =>
      simp only [hd1, ↓reduceIte, List.filterMap_cons_none] at hEmpty
      unfold findIntBranch at hFind
      split at hFind
      · simp only [Option.some.injEq] at hFind
        subst hFind
        exact ⟨uid, by rw [h1]; exact hd1⟩
      · exact ih hEmpty hFind

/-- If `insertDropsExpr` flags `div = true`, then evaluating `e` can NEVER produce `.ok v`. -/
theorem insertDropsExpr_div_never_ok (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (e : CoreExpr)
    (hDiv : (insertDropsExpr fuel prog liveIn uid e).2.2.1 = true) :
    ∀ b env v, evalExpr b prog env e ≠ .ok v := by
  induction fuel generalizing liveIn uid e with
  | zero => simp [insertDropsExpr] at hDiv
  | succ fuel' ih =>
    intro b env v hEval
    cases b with
    | zero => simp [evalExpr] at hEval
    | succ b' =>
      cases e with
      | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
      | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
      | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _ | ctorTag _ _
      | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
      | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ =>
        simp [insertDropsExpr] at hDiv
      | trap _ _ =>
        simp [evalExpr] at hEval
      | letVal name ty rhs body =>
        simp only [insertDropsExpr] at hDiv
        generalize hr : insertDropsExpr fuel' prog liveIn uid rhs = rRes at hDiv
        rcases rRes with ⟨rhs', lR, divR, u1⟩
        dsimp only at hDiv
        simp only [evalExpr] at hEval
        cases hEvalR : evalExpr b' prog env rhs with
        | trap _ | outOfSteps | internalError _ => simp [hEvalR] at hEval
        | ok vr =>
          simp only [hEvalR] at hEval
          cases hdivR : divR with
          | true =>
            exact ih liveIn uid rhs (by rw [hr]; exact hdivR) b' env vr hEvalR
          | false =>
            simp only [hdivR, Bool.false_eq_true, ↓reduceIte] at hDiv
            generalize hb : insertDropsExpr fuel' prog (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body = bRes at hDiv
            rcases bRes with ⟨body', lB, divB, u2⟩
            dsimp only at hDiv
            cases hdivB : divB with
            | false => simp [hdivB] at hDiv
            | true =>
              exact ih _ u1 body (by rw [hb]; exact hdivB) b' ((name, vr) :: env) v hEval
      | caseBool scrut onT onF ty =>
        simp only [insertDropsExpr] at hDiv
        generalize ht : insertDropsExpr fuel' prog liveIn uid onT = tRes at hDiv
        rcases tRes with ⟨t', lT, divT, u1⟩
        generalize hf : insertDropsExpr fuel' prog liveIn u1 onF = fRes at hDiv
        rcases fRes with ⟨f', lF, divF, u2⟩
        dsimp only at hDiv
        cases hdivT : divT <;> cases hdivF : divF <;> simp [hdivT, hdivF] at hDiv
        simp only [evalExpr] at hEval
        cases hs : evalAtom env scrut with
        | trap _ | outOfSteps | internalError _ => simp [hs] at hEval
        | ok sv =>
          simp only [hs] at hEval
          cases sv with
          | bool b =>
            cases b
            · exact ih liveIn u1 onF (by rw [hf]; exact hdivF) b' env v hEval
            · exact ih liveIn uid onT (by rw [ht]; exact hdivT) b' env v hEval
          | _ => simp at hEval
      | caseInt scrut brs defBr ty =>
        simp only [insertDropsExpr] at hDiv
        generalize hbrs : insertDropsBranches fuel' prog liveIn uid brs = brsRes at hDiv
        rcases brsRes with ⟨proc, u1⟩
        generalize hdef : insertDropsExpr fuel' prog liveIn u1 defBr = defRes at hDiv
        rcases defRes with ⟨def', lDef, divDef, u2⟩
        dsimp only at hDiv
        cases hND : ((proc.filterMap fun (_, _, l, d) => if d then none else some l) ++
                     if divDef then [] else [lDef]) with
        | cons _ _ => simp [hND] at hDiv
        | nil =>
          have ⟨hProcEmpty, hDefEmpty⟩ := List.append_eq_nil_iff.mp hND
          have hDivDef : divDef = true := by
            cases h : divDef with
            | true => rfl
            | false => simp [h] at hDefEmpty
          simp only [evalExpr] at hEval
          cases hs : evalAtom env scrut with
          | trap _ | outOfSteps | internalError _ => simp [hs] at hEval
          | ok sv =>
            simp only [hs] at hEval
            cases sv with
            | int n =>
              simp only at hEval
              cases hfind : findIntBranch n brs with
              | none =>
                simp only [hfind] at hEval
                exact ih liveIn u1 defBr (by rw [hdef]; exact hDivDef) b' env v hEval
              | some br =>
                simp only [hfind] at hEval
                have hProcEmpty' : ((insertDropsBranches fuel' prog liveIn uid brs).1.filterMap
                    (fun (_, _, l, d) => if d then none else some l)) = [] := by
                  rw [hbrs]; exact hProcEmpty
                rcases insertDropsBranches_allDiv_implies_findIntBranch_div hProcEmpty' hfind with ⟨uBr, hBrDiv⟩
                exact ih liveIn uBr br hBrDiv b' env v hEval
            | _ => simp at hEval

/-! ### 5. Helper Lookup Lemmas for `insertProgramDrops` -/

theorem lookupFn_insertProgramDrops (prog : CoreProgram) (name : String) :
    lookupFn name (insertProgramDrops prog).functions =
    (lookupFn name prog.functions).map (insertFnDrops prog) := by
  unfold insertProgramDrops
  dsimp only
  induction prog.functions with
  | nil => rfl
  | cons fn rest ih =>
    unfold lookupFn
    have hName : (insertFnDrops prog fn).name = fn.name := by
      unfold insertFnDrops; split <;> rfl
    simp only [List.map_cons, hName]
    split
    · rfl
    · exact ih

theorem lookupClo_insertProgramDrops (prog : CoreProgram) (name : String) :
    lookupClo name (insertProgramDrops prog).closures =
    (lookupClo name prog.closures).map (insertCloDrops prog) := by
  unfold insertProgramDrops
  dsimp only
  induction prog.closures with
  | nil => rfl
  | cons clo rest ih =>
    unfold lookupClo
    have hName : (insertCloDrops prog clo).name = clo.name := rfl
    simp only [List.map_cons, hName]
    split
    · rfl
    · exact ih

/-! ### 6. Full CompCert-Style Program Semantic Preservation for `insertProgramDrops` -/

/-- Well-formedness predicate: no user expression in `prog` uses internal `_drp_*` / `_ret_*` names. -/
def ProgramNoReservedNames (prog : CoreProgram) : Prop :=
  (∀ fn ∈ prog.functions, ExprVars notDropName fn.body) ∧
  (∀ clo ∈ prog.closures, ExprVars notDropName clo.body)

private theorem insertDropsExpr_atom_safe {fuel : Nat} {prog : CoreProgram} {liveIn : LiveSet}
    {uid : Nat} {e : CoreExpr} (hVars : ExprVars notDropName e) :
    ∀ a, (insertDropsExpr fuel prog liveIn uid e).1 = .atom a → AtomVars notDrpName a := by
  induction fuel generalizing liveIn uid e with
  | zero =>
    intro a hEq
    simp only [insertDropsExpr] at hEq
    subst hEq
    cases a with
    | var name _ => exact hVars.1
    | _ => trivial
  | succ fuel' ih =>
    intro a hEq
    cases e with
    | atom a0 =>
      simp only [insertDropsExpr, CoreExpr.atom.injEq] at hEq
      subst hEq
      cases a0 with
      | var name _ => exact hVars.1
      | _ => trivial
    | letVal name ty rhs body =>
      simp only [insertDropsExpr] at hEq
      generalize hr : insertDropsExpr fuel' prog liveIn uid rhs = rRes at hEq
      rcases rRes with ⟨rhs', lR, divR, u1⟩
      dsimp only at hEq
      cases hdivR : divR with
      | true =>
        simp only [hdivR, ↓reduceIte] at hEq
        exact ih hVars.1 a (by rw [hr]; exact hEq)
      | false =>
        simp only [hdivR, Bool.false_eq_true, ↓reduceIte] at hEq
        generalize hb : insertDropsExpr fuel' prog (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body = bRes at hEq
        rcases bRes with ⟨body', lB, divB, u2⟩
        dsimp only at hEq
        cases divB <;> simp at hEq
    | caseBool _ _ _ _ =>
      simp only [insertDropsExpr] at hEq
      split at hEq
      · cases hEq
      · split at hEq
        · cases hEq
        · split at hEq <;> cases hEq
    | caseInt _ _ _ _ =>
      simp only [insertDropsExpr] at hEq
      split at hEq <;> cases hEq
    | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
    | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
    | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _ | ctorTag _ _
    | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
      simp [insertDropsExpr] at hEq

private theorem findIntBranch_rawMap {n : Int} {fuel' : Nat} {prog : CoreProgram}
    {liveIn : LiveSet} {uid : Nat} {brs : List (Int × CoreExpr)} {br : CoreExpr}
    (hFind : findIntBranch n brs = some br) :
    ∃ u, findIntBranch n ((insertDropsBranches fuel' prog liveIn uid brs).1.map (fun (k, e, _, _) => (k, e))) =
         some (insertDropsExpr fuel' prog liveIn u br).1 := by
  induction brs generalizing uid with
  | nil => simp [findIntBranch] at hFind
  | cons kv rest ih =>
    rcases kv with ⟨k, e⟩
    unfold findIntBranch at hFind
    unfold insertDropsBranches
    dsimp only
    split at hFind
    · rename_i hEq
      simp only [Option.some.injEq] at hFind
      subst hFind
      exact ⟨uid, by simp [findIntBranch, hEq]⟩
    · rename_i hNe
      rcases ih (uid := (insertDropsExpr fuel' prog liveIn uid e).2.2.2) hFind with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      simp only [List.map_cons, findIntBranch, hNe]
      exact hu

private theorem findIntBranch_rawMap_none {n : Int} {fuel' : Nat} {prog : CoreProgram}
    {liveIn : LiveSet} {uid : Nat} {brs : List (Int × CoreExpr)}
    (hNone : findIntBranch n brs = none) :
    findIntBranch n ((insertDropsBranches fuel' prog liveIn uid brs).1.map (fun (k, e, _, _) => (k, e))) = none := by
  induction brs generalizing uid with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, e⟩
    unfold findIntBranch at hNone
    split at hNone
    · cases hNone
    · rename_i hNe
      unfold insertDropsBranches
      simp only [List.map_cons, findIntBranch, hNe]
      exact ih hNone

private theorem findIntBranch_wrapCaseInt {n : Int} {fuel' : Nat} {prog : CoreProgram}
    {liveIn commonLive : LiveSet} {uid uidW : Nat} {brs : List (Int × CoreExpr)} {br : CoreExpr}
    (hFind : findIntBranch n brs = some br) :
    ∃ u dropsW uidWrap,
      findIntBranch n (wrapCaseIntBranches commonLive uidW (insertDropsBranches fuel' prog liveIn uid brs).1).1 =
      some (wrapDropsAtExit dropsW (insertDropsExpr fuel' prog liveIn u br).1 uidWrap).1 ∨
      findIntBranch n (wrapCaseIntBranches commonLive uidW (insertDropsBranches fuel' prog liveIn uid brs).1).1 =
      some (insertDropsExpr fuel' prog liveIn u br).1 := by
  induction brs generalizing uid uidW with
  | nil => simp [findIntBranch] at hFind
  | cons kv rest ih =>
    rcases kv with ⟨k, e⟩
    unfold findIntBranch at hFind
    unfold insertDropsBranches
    dsimp only
    generalize h1 : insertDropsExpr fuel' prog liveIn uid e = r1
    rcases r1 with ⟨e', l1, d1, u1⟩
    unfold wrapCaseIntBranches
    dsimp only
    split at hFind
    · rename_i hEq
      simp only [Option.some.injEq] at hFind
      subst hFind
      cases hd1 : d1 with
      | true =>
        refine ⟨uid, [], uidW, Or.inr ?_⟩
        simp [hd1, findIntBranch, hEq, h1]
      | false =>
        refine ⟨uid, l1.filter (fun (nm, _) => !(commonLive.any (·.1 == nm))), uidW, Or.inl ?_⟩
        simp [hd1, findIntBranch, hEq, h1]
    · rename_i hNe
      cases hd1 : d1 with
      | true =>
        simp only [↓reduceIte, findIntBranch, hNe]
        exact ih (uid := u1) (uidW := uidW) hFind
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, findIntBranch, hNe]
        exact ih (uid := u1) (uidW := (wrapDropsAtExit (l1.filter (fun (nm, _) => !(commonLive.any (·.1 == nm)))) e' uidW).2) hFind

private theorem findIntBranch_wrapCaseInt_none {n : Int} {fuel' : Nat} {prog : CoreProgram}
    {liveIn commonLive : LiveSet} {uid uidW : Nat} {brs : List (Int × CoreExpr)}
    (hNone : findIntBranch n brs = none) :
    findIntBranch n (wrapCaseIntBranches commonLive uidW (insertDropsBranches fuel' prog liveIn uid brs).1).1 = none := by
  induction brs generalizing uid uidW with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, e⟩
    unfold findIntBranch at hNone
    split at hNone
    · cases hNone
    · rename_i hNe
      unfold insertDropsBranches
      dsimp only
      generalize h1 : insertDropsExpr fuel' prog liveIn uid e = r1
      rcases r1 with ⟨e', l1, d1, u1⟩
      unfold wrapCaseIntBranches
      dsimp only
      cases hd1 : d1 with
      | true =>
        simp only [↓reduceIte, findIntBranch, hNe]
        exact ih hNone
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, findIntBranch, hNe]
        exact ih hNone

/-- Helper: simulating `insertFnDrops prog fn`'s body from an evaluation of `fn.body`. -/
private theorem evalFnDrops_body
    (prog : CoreProgram) (fn : CoreFn) (env : ValEnv) (res : EvalResult)
    (hVars : ExprVars notDropName fn.body) (hNe : res ≠ .outOfSteps)
    (hSim : ∀ fuel liveIn, ∃ b',
      evalExpr b' (insertProgramDrops prog) env (insertDropsExpr fuel prog liveIn 0 fn.body).1 = res) :
    ∃ b', evalExpr b' (insertProgramDrops prog) env (insertFnDrops prog fn).body = res := by
  unfold insertFnDrops
  by_cases hgen : fn.isCompilerGenerated = true
  · simp only [hgen, ↓reduceIte]
    rcases hSim 0 [] with ⟨b', hB⟩
    simp only [insertDropsExpr_zero] at hB
    exact ⟨b', hB⟩
  · simp only [hgen]
    rcases hSim 8192 (fn.params.filter (fun (_, t) => prog.needsDrop t)) with ⟨b', hB⟩
    generalize hDrop : insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)) 0 fn.body = dRes at hB ⊢
    rcases dRes with ⟨body1, remLive, div, uid1⟩
    dsimp only at hB ⊢
    cases hdiv : div with
    | true =>
      exact ⟨b', hB⟩
    | false =>
      have hAtomSafe : ∀ a, body1 = .atom a → AtomVars notDrpName a := by
        intro a ha; exact insertDropsExpr_atom_safe hVars a (by rw [hDrop]; exact ha)
      exact ⟨b' + remLive.length + 2,
        evalExpr_wrapDropsAtExit_preserves remLive (insertProgramDrops prog) body1 uid1 b' env res hNe hAtomSafe hB⟩

/-- Helper: simulating `insertCloDrops prog clo`'s body from an evaluation of `clo.body`. -/
private theorem evalCloDrops_body
    (prog : CoreProgram) (clo : CoreClosureFn) (env : ValEnv) (res : EvalResult)
    (hVars : ExprVars notDropName clo.body) (hNe : res ≠ .outOfSteps)
    (hSim : ∀ fuel liveIn, ∃ b',
      evalExpr b' (insertProgramDrops prog) env (insertDropsExpr fuel prog liveIn 0 clo.body).1 = res) :
    ∃ b', evalExpr b' (insertProgramDrops prog) env (insertCloDrops prog clo).body = res := by
  unfold insertCloDrops
  dsimp only
  rcases hSim 8192 (clo.params.filter (fun (_, t) => prog.needsDrop t)) with ⟨b', hB⟩
  generalize hDrop : insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)) 0 clo.body = dRes at hB ⊢
  rcases dRes with ⟨body1, remLive, div, uid1⟩
  dsimp only at hB ⊢
  cases hdiv : div with
  | true =>
    exact ⟨b', hB⟩
  | false =>
    have hAtomSafe : ∀ a, body1 = .atom a → AtomVars notDrpName a := by
      intro a ha; exact insertDropsExpr_atom_safe hVars a (by rw [hDrop]; exact ha)
    exact ⟨b' + remLive.length + 2,
      evalExpr_wrapDropsAtExit_preserves remLive (insertProgramDrops prog) body1 uid1 b' env res hNe hAtomSafe hB⟩

/-- **Main CompCert-Style Operational Semantic Preservation Theorem:**
    For any program `prog` free of reserved internal `_drp_*`/`_ret_*` variable names,
    evaluating any transformed expression `(insertDropsExpr fuel prog liveIn uid e).1` inside
    `insertProgramDrops prog` produces the **exact same `EvalResult`** as evaluating `e` inside
    `prog` (for every terminating or trapping computation `res ≠ .outOfSteps`). -/
theorem insertProgramDrops_preserves_eval (prog : CoreProgram) (hProg : ProgramNoReservedNames prog)
    (budget : Nat) :
    ∀ (fuel : Nat) (liveIn : LiveSet) (uid : Nat) (e : CoreExpr)
      (env1 env2 : ValEnv) (res : EvalResult),
      ExprVars notDropName e →
      EnvEquiv notDropName env1 env2 →
      res ≠ .outOfSteps →
      evalExpr budget prog env1 e = res →
      ∃ b', evalExpr b' (insertProgramDrops prog) env2
        (insertDropsExpr fuel prog liveIn uid e).1 = res := by
  induction budget with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ hNe hEval
    simp [evalExpr] at hEval
    exact absurd hEval.symm hNe
  | succ b' ih =>
    have ihDirect : ∀ (e : CoreExpr) (env1 env2 : ValEnv) (res : EvalResult),
        ExprVars notDropName e → EnvEquiv notDropName env1 env2 → res ≠ .outOfSteps →
        evalExpr (b' + 1) prog env1 e = res →
        ∃ bOut, evalExpr bOut (insertProgramDrops prog) env2 e = res := by
      intro e env1 env2 res hVars hEnv hNe hEval
      cases e with
      | atom a =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | stringLit s => exact ⟨1, by simpa [evalExpr] using hEval⟩
      | unary op a ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | binary op l r ty =>
        exact ⟨1, by
          simp only [evalExpr] at hEval ⊢
          rw [← evalAtom_envEquiv hEnv hVars.1, ← evalAtom_envEquiv hEnv hVars.2]; exact hEval⟩
      | callForeign cSym args ty => exact ⟨1, by simpa [evalExpr] using hEval⟩
      | makeClosure clo caps ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtoms_envEquiv hEnv hVars]; exact hEval⟩
      | makeTuple es ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtoms_envEquiv hEnv hVars]; exact hEval⟩
      | tupleProj t idx ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | makeRecord mn fs ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtoms_envEquiv hEnv hVars]; exact hEval⟩
      | recordProj t mn idx ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | recordSetInPlace t mn idx v ty =>
        exact ⟨1, by
          simp only [evalExpr] at hEval ⊢
          rw [← evalAtom_envEquiv hEnv hVars.1, ← evalAtom_envEquiv hEnv hVars.2]; exact hEval⟩
      | makeCtor mn tag fs ty =>
        exact ⟨1, by
          simp only [evalExpr, insertProgramDrops] at hEval ⊢
          rw [← evalAtoms_envEquiv hEnv hVars]; exact hEval⟩
      | ctorTag t mn =>
        exact ⟨1, by
          simp only [evalExpr, insertProgramDrops] at hEval ⊢
          rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | ctorProj t mn tag idx ty =>
        exact ⟨1, by
          simp only [evalExpr, insertProgramDrops] at hEval ⊢
          rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | makeArray es et =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtoms_envEquiv hEnv hVars]; exact hEval⟩
      | arraySet a i v et =>
        exact ⟨1, by
          simp only [evalExpr] at hEval ⊢
          rw [← evalAtom_envEquiv hEnv hVars.1, ← evalAtom_envEquiv hEnv hVars.2.1,
              ← evalAtom_envEquiv hEnv hVars.2.2]; exact hEval⟩
      | arraySwap a i j et =>
        exact ⟨1, by
          simp only [evalExpr] at hEval ⊢
          rw [← evalAtom_envEquiv hEnv hVars.1, ← evalAtom_envEquiv hEnv hVars.2.1,
              ← evalAtom_envEquiv hEnv hVars.2.2]; exact hEval⟩
      | borrowVal t ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | takeOwned t ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | cloneVal t ty =>
        exact ⟨1, by simp only [evalExpr] at hEval ⊢; rw [← evalAtom_envEquiv hEnv hVars]; exact hEval⟩
      | dropVal _ _ => exact ⟨1, by simpa [evalExpr] using hEval⟩
      | freeShallow _ => exact ⟨1, by simpa [evalExpr] using hEval⟩
      | trap _ _ => exact ⟨1, by simpa [evalExpr] using hEval⟩
      | callDirect fnName args retTy =>
        simp only [evalExpr] at hEval
        cases hfn : lookupFn fnName prog.functions with
        | none =>
          simp only [hfn] at hEval
          exact ⟨1, by simp [evalExpr, lookupFn_insertProgramDrops, hfn, hEval]⟩
        | some fn =>
          simp only [hfn] at hEval
          have hFnVars : ExprVars notDropName fn.body := hProg.1 fn (lookupFn_mem hfn)
          have hP : (insertFnDrops prog fn).params = fn.params := by
            unfold insertFnDrops; split <;> rfl
          by_cases har : (args.length != fn.params.length) = true
          · simp only [har] at hEval
            exact ⟨1, by simp only [evalExpr, lookupFn_insertProgramDrops, hfn, Option.map_some, hP, har]; exact hEval⟩
          · simp only [har] at hEval
            cases hat : evalAtoms env1 args [] with
            | error er =>
              simp only [hat] at hEval
              exact ⟨1, by
                simp only [evalExpr, lookupFn_insertProgramDrops, hfn, Option.map_some, hP, har,
                           ← evalAtoms_envEquiv hEnv hVars, hat]
                exact hEval⟩
            | ok argVals =>
              simp only [hat] at hEval
              let callEnv := (fn.params.map Prod.fst).zip argVals
              rcases evalFnDrops_body prog fn callEnv res hFnVars hNe
                (fun fuel liveIn => ih fuel liveIn 0 fn.body callEnv callEnv res hFnVars (EnvEquiv.refl _ _) hNe hEval)
                with ⟨bBody, hBody⟩
              exact ⟨bBody + 1, by
                simp only [evalExpr, lookupFn_insertProgramDrops, hfn, Option.map_some, hP, har,
                           ← evalAtoms_envEquiv hEnv hVars, hat]
                exact hBody⟩
      | callClosure callee args retTy =>
        simp only [evalExpr] at hEval
        have hCalEq : evalAtom env2 callee = evalAtom env1 callee := (evalAtom_envEquiv hEnv hVars.1).symm
        cases hc : evalAtom env1 callee with
        | trap _ | outOfSteps | internalError _ =>
          simp only [hc] at hEval
          exact ⟨1, by simp only [evalExpr, hCalEq, hc]; exact hEval⟩
        | ok cv =>
          simp only [hc] at hEval
          cases cv with
          | closure cloName capVals =>
            simp only at hEval
            cases hclo : lookupClo cloName prog.closures with
            | none =>
              simp only [hclo] at hEval
              exact ⟨1, by simp only [evalExpr, hCalEq, hc, lookupClo_insertProgramDrops, hclo]; exact hEval⟩
            | some clo =>
              simp only [hclo] at hEval
              have hCloVars : ExprVars notDropName clo.body := hProg.2 clo (lookupClo_mem hclo)
              have hP : (insertCloDrops prog clo).params = clo.params := rfl
              have hC : (insertCloDrops prog clo).captures = clo.captures := rfl
              by_cases hcap : (capVals.length != clo.captures.length) = true
              · simp only [hcap] at hEval
                exact ⟨1, by simp only [evalExpr, hCalEq, hc, lookupClo_insertProgramDrops, hclo, Option.map_some, hC, hcap]; exact hEval⟩
              · simp only [hcap] at hEval
                by_cases har : (args.length != clo.params.length) = true
                · simp only [har] at hEval
                  exact ⟨1, by simp only [evalExpr, hCalEq, hc, lookupClo_insertProgramDrops, hclo, Option.map_some, hP, hC, hcap, har]; exact hEval⟩
                · simp only [har] at hEval
                  cases hat : evalAtoms env1 args [] with
                  | error er =>
                    simp only [hat] at hEval
                    exact ⟨1, by
                      simp only [evalExpr, hCalEq, hc, lookupClo_insertProgramDrops, hclo, Option.map_some, hP, hC, hcap, har,
                                 ← evalAtoms_envEquiv hEnv hVars.2, hat]
                      exact hEval⟩
                  | ok argVals =>
                    simp only [hat] at hEval
                    let callEnv := (clo.params.map Prod.fst).zip argVals ++ (clo.captures.map Prod.fst).zip capVals
                    rcases evalCloDrops_body prog clo callEnv res hCloVars hNe
                      (fun fuel liveIn => ih fuel liveIn 0 clo.body callEnv callEnv res hCloVars (EnvEquiv.refl _ _) hNe hEval)
                      with ⟨bBody, hBody⟩
                    exact ⟨bBody + 1, by
                      simp only [evalExpr, hCalEq, hc,
                                 lookupClo_insertProgramDrops, hclo, Option.map_some, hP, hC, hcap, har,
                                 ← evalAtoms_envEquiv hEnv hVars.2, hat]
                      exact hBody⟩
          | _ =>
            exact ⟨1, by simp only [evalExpr, hCalEq, hc]; exact hEval⟩
      | letVal name ty rhs body =>
        simp only [evalExpr] at hEval
        cases hr : evalExpr b' prog env1 rhs with
        | outOfSteps => simp [hr] at hEval; exact absurd hEval.symm hNe
        | trap r =>
          simp only [hr] at hEval; subst hEval
          rcases ih 0 [] 0 rhs env1 env2 (.trap r) hVars.1 hEnv (by simp) hr with ⟨bR, hR⟩
          simp only [insertDropsExpr_zero] at hR
          exact ⟨bR + 1, by simp [evalExpr, hR]⟩
        | internalError m =>
          simp only [hr] at hEval; subst hEval
          rcases ih 0 [] 0 rhs env1 env2 (.internalError m) hVars.1 hEnv (by simp) hr with ⟨bR, hR⟩
          simp only [insertDropsExpr_zero] at hR
          exact ⟨bR + 1, by simp [evalExpr, hR]⟩
        | ok vr =>
          simp only [hr] at hEval
          rcases ih 0 [] 0 rhs env1 env2 (.ok vr) hVars.1 hEnv (by simp) hr with ⟨bR, hR⟩
          rcases ih 0 [] 0 body ((name, vr) :: env1) ((name, vr) :: env2) res hVars.2 (hEnv.cons name vr) hNe hEval with ⟨bB, hB⟩
          simp only [insertDropsExpr_zero] at hR hB
          have hR' := evalExpr_budget_monotone (Nat.le_max_left bR bB) (by simp) hR
          have hB' := evalExpr_budget_monotone (Nat.le_max_right bR bB) hNe hB
          exact ⟨max bR bB + 1, by simp only [evalExpr, hR']; exact hB'⟩
      | caseBool scrut onT onF ty =>
        simp only [evalExpr] at hEval
        have hSEq : evalAtom env2 scrut = evalAtom env1 scrut := (evalAtom_envEquiv hEnv hVars.1).symm
        cases hs : evalAtom env1 scrut with
        | trap _ | outOfSteps | internalError _ =>
          simp only [hs] at hEval
          exact ⟨1, by simp only [evalExpr, hSEq, hs]; exact hEval⟩
        | ok sv =>
          simp only [hs] at hEval
          cases sv with
          | bool bv =>
            cases bv
            · rcases ih 0 [] 0 onF env1 env2 res hVars.2.2 hEnv hNe hEval with ⟨bF, hF⟩
              simp only [insertDropsExpr_zero] at hF
              exact ⟨bF + 1, by simp only [evalExpr, hSEq, hs]; exact hF⟩
            · rcases ih 0 [] 0 onT env1 env2 res hVars.2.1 hEnv hNe hEval with ⟨bT, hT⟩
              simp only [insertDropsExpr_zero] at hT
              exact ⟨bT + 1, by simp only [evalExpr, hSEq, hs]; exact hT⟩
          | _ =>
            exact ⟨1, by simp only [evalExpr, hSEq, hs]; exact hEval⟩
      | caseInt scrut brs defBr ty =>
        simp only [evalExpr] at hEval
        have hSEq : evalAtom env2 scrut = evalAtom env1 scrut := (evalAtom_envEquiv hEnv hVars.1).symm
        cases hs : evalAtom env1 scrut with
        | trap _ | outOfSteps | internalError _ =>
          simp only [hs] at hEval
          exact ⟨1, by simp only [evalExpr, hSEq, hs]; exact hEval⟩
        | ok sv =>
          simp only [hs] at hEval
          cases sv with
          | int n =>
            simp only at hEval
            cases hf : findIntBranch n brs with
            | none =>
              simp only [hf] at hEval
              rcases ih 0 [] 0 defBr env1 env2 res hVars.2.2 hEnv hNe hEval with ⟨bD, hD⟩
              simp only [insertDropsExpr_zero] at hD
              exact ⟨bD + 1, by simp only [evalExpr, hSEq, hs, hf]; exact hD⟩
            | some br =>
              simp only [hf] at hEval
              rcases ih 0 [] 0 br env1 env2 res (findIntBranch_vars hVars.2.1 hf) hEnv hNe hEval with ⟨bBr, hBr⟩
              simp only [insertDropsExpr_zero] at hBr
              exact ⟨bBr + 1, by simp only [evalExpr, hSEq, hs, hf]; exact hBr⟩
          | _ =>
            exact ⟨1, by simp only [evalExpr, hSEq, hs]; exact hEval⟩

    -- Main induction step over `fuel` for `insertDropsExpr` at budget `b' + 1`!
    intro fuel liveIn uid e env1 env2 res hVars hEnv hNe hEval
    cases fuel with
    | zero =>
      simp only [insertDropsExpr]
      exact ihDirect e env1 env2 res hVars hEnv hNe hEval
    | succ fuel' =>
      cases e with
      | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
      | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
      | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _ | ctorTag _ _
      | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
      | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
        simp only [insertDropsExpr]
        exact ihDirect _ env1 env2 res hVars hEnv hNe hEval
      | letVal name ty rhs body =>
        simp only [insertDropsExpr]
        generalize hrDrop : insertDropsExpr fuel' prog liveIn uid rhs = rRes
        rcases rRes with ⟨rhs', lR, divR, u1⟩
        dsimp only
        simp only [evalExpr] at hEval
        cases hrEval : evalExpr b' prog env1 rhs with
        | outOfSteps => simp [hrEval] at hEval; exact absurd hEval.symm hNe
        | trap r =>
          simp only [hrEval] at hEval; subst hEval
          rcases ih fuel' liveIn uid rhs env1 env2 (.trap r) hVars.1 hEnv (by simp) hrEval with ⟨bR, hR⟩
          rw [hrDrop] at hR; dsimp only at hR
          cases divR with
          | true => exact ⟨bR, hR⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            generalize hbD : insertDropsExpr fuel' prog (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body = bRes
            rcases bRes with ⟨body', lB, divB, u2⟩
            dsimp only
            cases divB <;> exact ⟨bR + 1, by simp [evalExpr, hR]⟩
        | internalError m =>
          simp only [hrEval] at hEval; subst hEval
          rcases ih fuel' liveIn uid rhs env1 env2 (.internalError m) hVars.1 hEnv (by simp) hrEval with ⟨bR, hR⟩
          rw [hrDrop] at hR; dsimp only at hR
          cases divR with
          | true => exact ⟨bR, hR⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            generalize hbD : insertDropsExpr fuel' prog (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body = bRes
            rcases bRes with ⟨body', lB, divB, u2⟩
            dsimp only
            cases divB <;> exact ⟨bR + 1, by simp [evalExpr, hR]⟩
        | ok vr =>
          simp only [hrEval] at hEval
          have hNotDivR : divR = false := by
            cases hd : divR with
            | false => rfl
            | true =>
              exfalso
              exact insertDropsExpr_div_never_ok fuel' prog liveIn uid rhs (by rw [hrDrop]; exact hd) b' env1 vr hrEval
          simp only [hNotDivR, Bool.false_eq_true, ↓reduceIte]
          rcases ih fuel' liveIn uid rhs env1 env2 (.ok vr) hVars.1 hEnv (by simp) hrEval with ⟨bR, hR⟩
          rw [hrDrop] at hR; dsimp only at hR
          rcases ih fuel' (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body ((name, vr) :: env1) ((name, vr) :: env2) res
            hVars.2 (hEnv.cons name vr) hNe hEval with ⟨bB, hB⟩
          generalize hbDrop : insertDropsExpr fuel' prog (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body = bRes at hB ⊢
          rcases bRes with ⟨body', lB, divB, u2⟩
          dsimp only at hB ⊢
          cases divB with
          | true =>
            have hR' := evalExpr_budget_monotone (Nat.le_max_left bR bB) (by simp) hR
            have hB' := evalExpr_budget_monotone (Nat.le_max_right bR bB) hNe hB
            exact ⟨max bR bB + 1, by simp only [↓reduceIte, evalExpr, hR']; exact hB'⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hStill : (lB.any fun (n, _) => n == name) = true
            · simp only [hStill, ↓reduceIte]
              have hAtomSafe : ∀ a, body' = .atom a → AtomVars notDrpName a := by
                intro a ha
                exact insertDropsExpr_atom_safe hVars.2 a (by rw [hbDrop]; exact ha)
              have hWrap := evalExpr_wrapDropsAtExit_preserves [(name, ty)] (insertProgramDrops prog)
                body' u2 bB ((name, vr) :: env2) res hNe hAtomSafe hB
              have hR' := evalExpr_budget_monotone (Nat.le_max_left bR (bB + 1 + 2)) (by simp) hR
              have hB' := evalExpr_budget_monotone (Nat.le_max_right bR (bB + 1 + 2)) hNe hWrap
              exact ⟨max bR (bB + 1 + 2) + 1, by simp only [evalExpr, hR']; exact hB'⟩
            · simp only [hStill]
              have hR' := evalExpr_budget_monotone (Nat.le_max_left bR bB) (by simp) hR
              have hB' := evalExpr_budget_monotone (Nat.le_max_right bR bB) hNe hB
              exact ⟨max bR bB + 1, by simp only [evalExpr, hR', Bool.false_eq_true, ↓reduceIte]; exact hB'⟩
      | caseBool scrut onT onF ty =>
        simp only [insertDropsExpr]
        generalize htDrop : insertDropsExpr fuel' prog liveIn uid onT = tRes
        rcases tRes with ⟨t', lT, divT, u1⟩
        generalize hfDrop : insertDropsExpr fuel' prog liveIn u1 onF = fRes
        rcases fRes with ⟨f', lF, divF, u2⟩
        dsimp only
        simp only [evalExpr] at hEval
        have hScrutEq : evalAtom env2 scrut = evalAtom env1 scrut := (evalAtom_envEquiv hEnv hVars.1).symm
        cases hs : evalAtom env1 scrut with
        | trap _ | outOfSteps | internalError _ =>
          simp only [hs] at hEval
          cases divT <;> cases divF <;> exact ⟨1, by simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hEval⟩
        | ok sv =>
          simp only [hs] at hEval
          cases sv with
          | bool bv =>
            cases bv
            · -- False branch (`onF`)
              rcases ih fuel' liveIn u1 onF env1 env2 res hVars.2.2 hEnv hNe hEval with ⟨bF, hF⟩
              rw [hfDrop] at hF; dsimp only at hF
              cases divT <;> cases divF
              · have hAtomSafe : ∀ a, f' = .atom a → AtomVars notDrpName a := by
                  intro a ha; exact insertDropsExpr_atom_safe hVars.2.2 a (by rw [hfDrop]; exact ha)
                let commonLive := liveIn.filter fun (n, _) => lT.any (·.1 == n) && lF.any (·.1 == n)
                let extraF := lF.filter fun (n, _) => !(commonLive.any (·.1 == n))
                let u3 := (wrapDropsAtExit (lT.filter fun (n, _) => !(commonLive.any (·.1 == n))) t' u2).2
                have hWrap := evalExpr_wrapDropsAtExit_preserves extraF (insertProgramDrops prog)
                  f' u3 bF env2 res hNe hAtomSafe hF
                exact ⟨(bF + extraF.length + 2) + 1, by
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]
                  exact hWrap⟩
              · exact ⟨bF + 1, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hF⟩
              · exact ⟨bF + 1, by simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hF⟩
              · exact ⟨bF + 1, by simp only [Bool.true_and, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hF⟩
            · -- True branch (`onT`)
              rcases ih fuel' liveIn uid onT env1 env2 res hVars.2.1 hEnv hNe hEval with ⟨bT, hT⟩
              rw [htDrop] at hT; dsimp only at hT
              cases divT <;> cases divF
              · have hAtomSafe : ∀ a, t' = .atom a → AtomVars notDrpName a := by
                  intro a ha; exact insertDropsExpr_atom_safe hVars.2.1 a (by rw [htDrop]; exact ha)
                let commonLive := liveIn.filter fun (n, _) => lT.any (·.1 == n) && lF.any (·.1 == n)
                let extraT := lT.filter fun (n, _) => !(commonLive.any (·.1 == n))
                have hWrap := evalExpr_wrapDropsAtExit_preserves extraT (insertProgramDrops prog)
                  t' u2 bT env2 res hNe hAtomSafe hT
                exact ⟨(bT + extraT.length + 2) + 1, by
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]
                  exact hWrap⟩
              · exact ⟨bT + 1, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hT⟩
              · exact ⟨bT + 1, by simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hT⟩
              · exact ⟨bT + 1, by simp only [Bool.true_and, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hT⟩
          | _ =>
            cases divT <;> cases divF <;> exact ⟨1, by simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, evalExpr, hScrutEq, hs]; exact hEval⟩
      | caseInt scrut brs defBr ty =>
        simp only [insertDropsExpr]
        generalize hbrsDrop : insertDropsBranches fuel' prog liveIn uid brs = brsRes
        rcases brsRes with ⟨proc, u1⟩
        generalize hdefDrop : insertDropsExpr fuel' prog liveIn u1 defBr = defRes
        rcases defRes with ⟨def', lDef, divDef, u2⟩
        dsimp only
        simp only [evalExpr] at hEval
        have hScrutEq : evalAtom env2 scrut = evalAtom env1 scrut := (evalAtom_envEquiv hEnv hVars.1).symm
        cases hs : evalAtom env1 scrut with
        | trap _ | outOfSteps | internalError _ =>
          simp only [hs] at hEval
          split <;> exact ⟨1, by simp only [evalExpr, hScrutEq, hs]; exact hEval⟩
        | ok sv =>
          simp only [hs] at hEval
          cases sv with
          | int n =>
            simp only at hEval
            cases hf : findIntBranch n brs with
            | none =>
              simp only [hf] at hEval
              rcases ih fuel' liveIn u1 defBr env1 env2 res hVars.2.2 hEnv hNe hEval with ⟨bD, hD⟩
              rw [hdefDrop] at hD; dsimp only at hD
              split
              · have hNone' : findIntBranch n (proc.map fun (k, e, _, _) => (k, e)) = none := by
                  have := findIntBranch_rawMap_none (fuel' := fuel') (prog := prog) (liveIn := liveIn) (uid := uid) hf
                  rw [hbrsDrop] at this; exact this
                exact ⟨bD + 1, by simp only [evalExpr, hScrutEq, hs, hNone']; exact hD⟩
              · rename_i firstL restLs _
                let commonLive := liveIn.filter fun (nm, _) => (firstL :: restLs).all (fun ls => ls.any (·.1 == nm))
                have hNone' : findIntBranch n (wrapCaseIntBranches commonLive u2 proc).1 = none := by
                  have := findIntBranch_wrapCaseInt_none (fuel' := fuel') (prog := prog) (liveIn := liveIn)
                    (commonLive := commonLive) (uid := uid) (uidW := u2) hf
                  rw [hbrsDrop] at this; exact this
                cases hdivD : divDef with
                | true =>
                  exact ⟨bD + 1, by
                    simp only [evalExpr, hScrutEq, hs]
                    rw [show findIntBranch n (wrapCaseIntBranches commonLive u2 proc).1 = none from hNone']
                    exact hD⟩
                | false =>
                  have hAtomSafe : ∀ a, def' = .atom a → AtomVars notDrpName a := by
                    intro a ha; exact insertDropsExpr_atom_safe hVars.2.2 a (by rw [hdefDrop]; exact ha)
                  let extraD := lDef.filter (fun (nm, _) => !(commonLive.any (·.1 == nm)))
                  let u3 := (wrapCaseIntBranches commonLive u2 proc).2
                  have hWrap := evalExpr_wrapDropsAtExit_preserves extraD (insertProgramDrops prog)
                    def' u3 bD env2 res hNe hAtomSafe hD
                  exact ⟨(bD + extraD.length + 2) + 1, by
                    simp only [evalExpr, hScrutEq, hs]
                    rw [show findIntBranch n (wrapCaseIntBranches commonLive u2 proc).1 = none from hNone']
                    exact hWrap⟩
            | some br =>
              simp only [hf] at hEval
              have hBrVars := findIntBranch_vars hVars.2.1 hf
              split
              · have hF' := findIntBranch_rawMap (fuel' := fuel') (prog := prog) (liveIn := liveIn) (uid := uid) hf
                rw [hbrsDrop] at hF'
                rcases hF' with ⟨uBr, hBrEq⟩
                rcases ih fuel' liveIn uBr br env1 env2 res hBrVars hEnv hNe hEval with ⟨bBr, hBr⟩
                exact ⟨bBr + 1, by simp only [evalExpr, hScrutEq, hs, hBrEq]; exact hBr⟩
              · rename_i firstL restLs _
                let commonLive := liveIn.filter fun (nm, _) => (firstL :: restLs).all (fun ls => ls.any (·.1 == nm))
                have hF' := findIntBranch_wrapCaseInt (fuel' := fuel') (prog := prog) (liveIn := liveIn)
                  (commonLive := commonLive) (uid := uid) (uidW := u2) hf
                rw [hbrsDrop] at hF'
                rcases hF' with ⟨uBr, dropsW, uidW, hBrWrapped | hBrRaw⟩
                · rcases ih fuel' liveIn uBr br env1 env2 res hBrVars hEnv hNe hEval with ⟨bBr, hBr⟩
                  have hAtomSafe : ∀ a, (insertDropsExpr fuel' prog liveIn uBr br).1 = .atom a → AtomVars notDrpName a :=
                    insertDropsExpr_atom_safe hBrVars
                  have hWrap := evalExpr_wrapDropsAtExit_preserves dropsW (insertProgramDrops prog)
                    (insertDropsExpr fuel' prog liveIn uBr br).1 uidW bBr env2 res hNe hAtomSafe hBr
                  exact ⟨(bBr + dropsW.length + 2) + 1, by
                    simp only [evalExpr, hScrutEq, hs]
                    rw [show findIntBranch n (wrapCaseIntBranches commonLive u2 proc).1 = some _ from hBrWrapped]
                    exact hWrap⟩
                · rcases ih fuel' liveIn uBr br env1 env2 res hBrVars hEnv hNe hEval with ⟨bBr, hBr⟩
                  exact ⟨bBr + 1, by
                    simp only [evalExpr, hScrutEq, hs]
                    rw [show findIntBranch n (wrapCaseIntBranches commonLive u2 proc).1 = some _ from hBrRaw]
                    exact hBr⟩
          | _ =>
            split <;> exact ⟨1, by simp only [evalExpr, hScrutEq, hs]; exact hEval⟩

/-- **Top-Level CompCert-Style Program Preservation Corollary (`evalMain`):**
    Deterministic drop insertion (`insertProgramDrops`) preserves the exact observable result
    (value or runtime trap) of `evalMain` on every program without reserved `_drp_`/`_ret_` names. -/
theorem insertProgramDrops_preserves_evalMain (prog : CoreProgram) (hProg : ProgramNoReservedNames prog)
    (budget : Nat) (res : EvalResult) (hNe : res ≠ .outOfSteps)
    (hMain : evalMain prog budget = res) :
    ∃ b', evalMain (insertProgramDrops prog) b' = res := by
  unfold evalMain at hMain ⊢
  cases hfn : lookupFn "main" prog.functions with
  | none =>
    simp only [hfn] at hMain
    exact ⟨budget, by simp [lookupFn_insertProgramDrops, hfn, hMain]⟩
  | some mainFn =>
    simp only [hfn] at hMain
    have hMainVars : ExprVars notDropName mainFn.body := hProg.1 mainFn (lookupFn_mem hfn)
    have hP : (insertFnDrops prog mainFn).params = mainFn.params := by
      unfold insertFnDrops; split <;> rfl
    by_cases hEmpty : (!mainFn.params.isEmpty) = true
    · simp only [hEmpty, ↓reduceIte] at hMain
      exact ⟨budget, by simp [lookupFn_insertProgramDrops, hfn, hP, hEmpty, hMain]⟩
    · simp only [hEmpty] at hMain
      rcases evalFnDrops_body prog mainFn [] res hMainVars hNe
        (fun fuel liveIn =>
          insertProgramDrops_preserves_eval prog hProg budget fuel liveIn 0 mainFn.body [] [] res
            hMainVars (EnvEquiv.refl _ _) hNe hMain)
        with ⟨b', hB⟩
      exact ⟨b', by
        simp only [lookupFn_insertProgramDrops, hfn, Option.map_some, hP, hEmpty]
        exact hB⟩

/-! ### 5. Heap-Balance Soundness: Zero Memory Leaks & Zero Double-Frees -/

/-- A single projection step into a heap container (distinguishing tuple, record, and ADT
    constructor fields so distinct fields of the same container are tracked independently). -/
inductive FieldStep where
  | tuple (idx : Nat)
  | record (idx : Nat)
  | ctor (tag : Nat) (idx : Nat)
  deriving Repr, BEq, DecidableEq

/-- True iff two field paths inside the same container overlap (identical field, ancestor of,
    or descendant of — mutually exclusive for ownership consumption!). -/
def pathsOverlap (p1 p2 : List FieldStep) : Bool :=
  p1.isPrefixOf p2 || p2.isPrefixOf p1

/-- A tracked borrow/projection capability pointing to `(rootOwner, path)` inside container
    `rootOwner`. `canConsume = true` ONLY for field projections out of owned/consumable
    containers (`recordProj`, `tupleProj`, `ctorProj`); `canConsume = false` for shared
    `.borrowVal` references (which can never be `.dropVal`'d or `.takeOwned`'d). -/
structure SlotCap where
  slotName : String
  rootOwner : String
  path : List FieldStep
  canConsume : Bool := true
  deriving Repr, BEq, DecidableEq

/-- Monotonic tree-capability state for tracked `.borrow` variables:
    - `slots`: EVERY projected/borrowed variable ever bound (never erased when an owner leaves `H`
      or a field is consumed, so dead slots are NEVER confused with caller-owned borrow params!).
    - `consumed`: EVERY `(rootOwner, path)` already consumed via `.takeOwned`/`.dropVal`. -/
structure SlotState where
  slots : List SlotCap
  consumed : List (String × List FieldStep)
  deriving Repr, BEq

def SlotState.empty : SlotState := { slots := [], consumed := [] }

def notRetName (s : String) : Prop := ¬isRetName s

private theorem notRetName_of_ne_ret_prefix {s : String}
    (h : s.toList.take 5 ≠ ['_', 'r', 'e', 't', '_']) : notRetName s := by
  intro ⟨id, hEq⟩
  have h1 : (s!"_ret_{id}").toList = '_' :: 'r' :: 'e' :: 't' :: '_' :: (toString id).toList := by
    change ("_ret_" ++ toString id).toList = _
    rw [String.toList_append]; rfl
  rw [hEq, h1] at h
  exact h rfl

/-- True iff no internal `_ret_*` exit-temporary name appears in `st.slots` or `st.consumed`. -/
def noRetInState (st : SlotState) : Prop :=
  (∀ c ∈ st.slots, notRetName c.slotName ∧ notRetName c.rootOwner) ∧
  (∀ cp ∈ st.consumed, notRetName cp.1)

/-- True iff slot capability `c` is currently live and valid under live owned handles `H` and
    consumed-field history `st.consumed`: its `rootOwner` is still in `H` AND no consumed path
    of `c.rootOwner` overlaps `c.path`. -/
def slotIsValid (H : List String) (st : SlotState) (c : SlotCap) : Bool :=
  H.contains c.rootOwner &&
  !(st.consumed.any fun (o, cp) => o == c.rootOwner && pathsOverlap cp c.path)

/-- True iff `a` is NOT an invalidated/dead tracked borrow slot (caller-owned borrow params
    absent from `st.slots` pass vacuously; every tracked slot in `st.slots` MUST satisfy
    `slotIsValid H st c = true`). Closes all clone/borrow/proj/tag/call/return UAF (`REG3B-2`)! -/
def atomNotDeadSlot (H : List String) (st : SlotState) (a : Atom) : Prop :=
  match a with
  | .var n _ => ∀ c ∈ st.slots, c.slotName = n -> slotIsValid H st c = true
  | _ => True

/-- True iff `owner` has ZERO partially-consumed child fields in `st` (required for whole-container
    deep moves, `.dropVal`, `.cloneVal`, `.borrowVal`, and closure calls). -/
def noConsumedFields (st : SlotState) (owner : String) : Prop :=
  ∀ p, (owner, p) ∉ st.consumed

/-- True iff every live variable in `ls` has zero partially-consumed child fields in `st`. -/
def noConsumedIn (ls : LiveSet) (st : SlotState) : Prop :=
  ∀ n ∈ ls.map Prod.fst, noConsumedFields st n

/-- True iff every `(name, ty)` pair in `ls` genuinely requires a drop (hence is non-borrow). -/
def LiveAllNeedsDrop (prog : CoreProgram) (ls : LiveSet) : Prop :=
  ∀ p ∈ ls, prog.needsDrop p.2 = true

/-- True iff a `letVal` binder `name` does not shadow any live owned handle in `H`, any tracked
    slot name or root owner in `st.slots`, or any owner in `st.consumed` (closes `REG2B-1`,
    `REG3B-1`, and owner-name resurrection!). -/
def freshBinderForState (H : List String) (st : SlotState) (name : String) : Prop :=
  name ∉ H ∧
  (∀ c ∈ st.slots, c.slotName ≠ name ∧ c.rootOwner ≠ name) ∧
  (∀ cp ∈ st.consumed, cp.1 ≠ name)

/-- Sound control-flow join polarity between entry `S_in`, branch state `S_br`, and joined `S_out`:
    - Every pre-case tracked slot remains tracked (`S_in.slots ⊆ S_out.slots`),
    - No branch-local slot escapes as a new capability (`S_out.slots ⊆ S_br.slots`),
    - Every consumed field from ANY branch stays permanently consumed (`S_br.consumed ⊆ S_out.consumed`). -/
def slotStateValidJoin (S_in S_out S_br : SlotState) : Prop :=
  (∀ c ∈ S_in.slots, c ∈ S_out.slots) ∧
  (∀ c ∈ S_out.slots, c ∈ S_br.slots) ∧
  (∀ cp ∈ S_br.consumed, cp ∈ S_out.consumed)

/-- Resolve `(rootOwner, path, canConsume)` of target `a` (either directly an owned handle in `H`
    at path `[]`, or a tracked slot in `st.slots` — preserving deadness through nested projections!). -/
def resolveSlotTarget (H : List String) (st : SlotState) : Atom -> Option (String × List FieldStep × Bool)
  | .var n _ =>
    if H.contains n then some (n, [], true)
    else
      match st.slots.find? (fun c => c.slotName == n) with
      | some c => some (c.rootOwner, c.path, c.canConsume)
      | none => none
  | _ => none

/-- Exact single-atom heap transition:
    - Forbids consuming/returning any dead tracked borrow slot (`atomNotDeadSlot H st a`),
    - Moving a drop-requiring owned handle requires `n ∈ H ∧ noConsumedFields st n` and removes `n` from `H`. -/
def HeapConsumeAtom (prog : CoreProgram) (H : List String) (st : SlotState) (a : Atom)
    (H' : List String) : Prop :=
  atomNotDeadSlot H st a ∧
  match a with
  | .var n t =>
    if prog.needsDrop t then n ∈ H ∧ noConsumedFields st n ∧ H' = H.filter (· != n)
    else H' = H
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => H' = H

/-- Non-consuming read-liveness check for tag reads and projection targets:
    requires `a` to be neither a dead borrow slot nor a moved owned handle. -/
def HeapReadAtom (prog : CoreProgram) (H : List String) (st : SlotState) (a : Atom) : Prop :=
  atomNotDeadSlot H st a ∧
  match a with
  | .var n t => prog.needsDrop t = true → n ∈ H
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => True

/-- Field-level projection read-liveness check (`.tupleProj`, `.recordProj`, `.ctorProj`):
    checks `HeapReadAtom` AND forbids reading any field `(owner, basePath ++ [step])` that
    overlaps an already-consumed path in `st.consumed` (closes `REG3B-2` non-borrow proj UAF!). -/
def HeapReadProjField (prog : CoreProgram) (H : List String) (st : SlotState)
    (a : Atom) (step : FieldStep) : Prop :=
  HeapReadAtom prog H st a ∧
  match resolveSlotTarget H st a with
  | some (owner, basePath, _) =>
    ∀ cp, (owner, cp) ∈ st.consumed -> pathsOverlap cp (basePath ++ [step]) = false
  | none => True

/-- Whole-container read-liveness check for operations that inspect every field of a container
    (`.cloneVal`, `.borrowVal`, `.callClosure` callee):
    forbids dead borrow slots (`atomNotDeadSlot`) AND partially-destructured owned containers! -/
def HeapReadWholeAtom (prog : CoreProgram) (H : List String) (st : SlotState) (a : Atom) : Prop :=
  atomNotDeadSlot H st a ∧
  match a with
  | .var n t => prog.needsDrop t = true → n ∈ H ∧ noConsumedFields st n
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => True

/-- Track `.borrow` bindings in `st.slots`:
    - Always strips any stale entry named `name` when `ty.isBorrow` (defense in depth for `REG3B-1`),
    - On `.recordProj`/`.tupleProj`/`.ctorProj`: records `(owner, basePath ++ [step], canConsume)`
      (even if already overlapping `st.consumed` or dead owner, so `slotIsValid` evaluates `false`
      and rejects subsequent `.dropVal`/`.cloneVal`/`.borrowVal`!),
    - On `.borrowVal t _`: records `(owner, basePath, canConsume := false)` so `.borrowVal` can
      NEVER be `.dropVal`'d AND becomes invalid if `owner` is dropped/freed/partially-destructured,
    - On `.atom (.var v _)`: copies `v`'s `SlotCap` under `name` so borrow aliasing inherits
      ownership and invalidation! -/
def bindSlotIfProj (H : List String) (st : SlotState) (name : String) (ty : Ty) (rhs : CoreExpr) :
    SlotState :=
  if ty.isBorrow && !(name.toList.take 5 == ['_', 'r', 'e', 't', '_']) && !(H.contains name) then
    let cleanSlots := st.slots.filter (fun c => c.slotName != name)
    match rhs with
    | .recordProj t _ i _ =>
      match resolveSlotTarget H st t with
      | some (owner, basePath, cc) =>
        { st with slots := { slotName := name, rootOwner := owner, path := basePath ++ [.record i], canConsume := cc } :: cleanSlots }
      | none => { st with slots := cleanSlots }
    | .tupleProj t i _ =>
      match resolveSlotTarget H st t with
      | some (owner, basePath, cc) =>
        { st with slots := { slotName := name, rootOwner := owner, path := basePath ++ [.tuple i], canConsume := cc } :: cleanSlots }
      | none => { st with slots := cleanSlots }
    | .ctorProj t _ tag i _ =>
      match resolveSlotTarget H st t with
      | some (owner, basePath, cc) =>
        { st with slots := { slotName := name, rootOwner := owner, path := basePath ++ [.ctor tag i], canConsume := cc } :: cleanSlots }
      | none => { st with slots := cleanSlots }
    | .borrowVal t _ =>
      match resolveSlotTarget H st t with
      | some (owner, basePath, _) =>
        { st with slots := { slotName := name, rootOwner := owner, path := basePath, canConsume := false } :: cleanSlots }
      | none => { st with slots := cleanSlots }
    | .atom (.var v _) =>
      if H.contains v then { st with slots := cleanSlots }
      else
        match st.slots.find? (fun c => c.slotName == v) with
        | some c => { st with slots := { c with slotName := name } :: cleanSlots }
        | none => { st with slots := cleanSlots }
    | _ => { st with slots := cleanSlots }
  else st

/-- Single-atom transition for `.takeOwned` and `.dropVal` with monotonic tree capability tracking:
    - **Owned handle (`t.isBorrow = false ∧ n ∈ H`):** requires zero partially-consumed child fields
      (`noConsumedFields st n`), removes `n` from `H`, and keeps `st` intact (so any existing
      slots pointing into `n` immediately fail `slotIsValid H' st`!).
    - **Projected `.borrow` slot (`t.isBorrow = true ∧ n ∉ H`):** requires a tracked `c ∈ st.slots`
      with `c.slotName = n`, `c.canConsume = true`, and `slotIsValid H st c = true`; appends
      `(c.rootOwner, c.path)` to `st.consumed` (immediately invalidating `c`, every alias, every
      descendant, and every ancestor via `slotIsValid` while keeping disjoint sibling fields valid!). -/
def HeapConsumeSlotOrOwned (H : List String) (st : SlotState) (a : Atom)
    (H' : List String) (st' : SlotState) : Prop :=
  match a with
  | .var n t =>
    (t.isBorrow = false ∧ n ∈ H ∧ noConsumedFields st n ∧
      H' = H.filter (· != n) ∧ st' = st) ∨
    (t.isBorrow = true ∧ n ∉ H ∧
      (∃ c ∈ st.slots, c.slotName = n ∧ c.canConsume = true ∧ slotIsValid H st c = true ∧
        H' = H ∧
        st' = { st with consumed := (c.rootOwner, c.path) :: st.consumed }))
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit =>
    H' = H ∧ st' = st

/-- Unconditional single-atom heap removal (used by `.freeShallow`):
    requires the container handle to be live in `H` (forbidding double-free!) and removes it,
    automatically invalidating all tracked slots pointing into it (since `rootOwner ∉ H'`). -/
def HeapConsumeAtomUncond (H : List String) (a : Atom) (H' : List String) : Prop :=
  match a with
  | .var n _ => n ∈ H ∧ H' = H.filter (· != n)
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => H' = H

inductive HeapConsumeAtoms (prog : CoreProgram) :
    List String -> SlotState -> List Atom -> List String -> Prop where
  | nil {H st} : HeapConsumeAtoms prog H st [] H
  | cons {H H1 H2 st a rest} :
      HeapConsumeAtom prog H st a H1 ->
      HeapConsumeAtoms prog H1 st rest H2 ->
      HeapConsumeAtoms prog H st (a :: rest) H2

/-- **Strict Exact-Once Tree-Capability Heap-Balance Judgment (`HeapBalanced`):**
    `HeapBalanced prog H_in S_in e H_out S_out` holds iff along EVERY execution path of `e`
    starting from live owned handles `H_in` and monotonic tree-capability state `S_in`:
    1. Every move, `.dropVal`, `.takeOwned`, `.cloneVal`, `.borrowVal`, `.callClosure`,
       projection, `.ctorTag`, and `.freeShallow` obeys exact-once ownership across both root
       containers AND nested field paths (**zero double-free, zero alias double-free, zero
       parent/child/clone/borrow/proj/return UAF, zero owned-or-borrow shadow double-free, zero
       owner-name resurrection, zero dropping borrow params or `.borrowVal` refs, zero whole-drop
       after partial field drop**),
    2. Every drop-requiring OR `.borrow` `letVal` binder satisfies `freshBinderForState H1 S1 name`,
    3. Every non-trapping exit path ends with exact live handle list `H_out` (**zero memory leaks**
       and **zero live slot capabilities** when `H_out = []` at function exit!). -/
inductive HeapBalanced (prog : CoreProgram) :
    List String -> SlotState -> CoreExpr -> List String -> SlotState -> Prop where
  | atom {H H' S a} :
      HeapConsumeAtom prog H S a H' ->
      HeapBalanced prog H S (.atom a) H' S
  | stringLit {H S s} :
      HeapBalanced prog H S (.stringLit s) H S
  | unary {H H' S op arg ty} :
      HeapConsumeAtom prog H S arg H' ->
      HeapBalanced prog H S (.unary op arg ty) H' S
  | binary {H H1 H2 S op l r ty} :
      HeapConsumeAtom prog H S l H1 ->
      HeapConsumeAtom prog H1 S r H2 ->
      HeapBalanced prog H S (.binary op l r ty) H2 S
  | callDirect {H H' S fn args ty} :
      HeapConsumeAtoms prog H S args H' ->
      HeapBalanced prog H S (.callDirect fn args ty) H' S
  | callForeign {H H' S cSym args ty} :
      HeapConsumeAtoms prog H S args H' ->
      HeapBalanced prog H S (.callForeign cSym args ty) H' S
  | makeClosure {H H' S clo caps ty} :
      HeapConsumeAtoms prog H S caps H' ->
      HeapBalanced prog H S (.makeClosure clo caps ty) H' S
  | callClosure {H H' S cal args ty} :
      HeapReadWholeAtom prog H S cal ->
      HeapConsumeAtoms prog H S args H' ->
      HeapBalanced prog H S (.callClosure cal args ty) H' S
  | makeTuple {H H' S elems ty} :
      HeapConsumeAtoms prog H S elems H' ->
      HeapBalanced prog H S (.makeTuple elems ty) H' S
  | tupleProj {H S t idx ty} :
      HeapReadProjField prog H S t (.tuple idx) ->
      HeapBalanced prog H S (.tupleProj t idx ty) H S
  | makeRecord {H H' S mn fs ty} :
      HeapConsumeAtoms prog H S fs H' ->
      HeapBalanced prog H S (.makeRecord mn fs ty) H' S
  | recordProj {H S t mn idx ty} :
      HeapReadProjField prog H S t (.record idx) ->
      HeapBalanced prog H S (.recordProj t mn idx ty) H S
  | recordSetInPlace {H H1 H2 S t mn idx v ty} :
      HeapConsumeAtom prog H S t H1 ->
      HeapConsumeAtom prog H1 S v H2 ->
      HeapBalanced prog H S (.recordSetInPlace t mn idx v ty) H2 S
  | makeCtor {H H' S mn tag fs ty} :
      HeapConsumeAtoms prog H S fs H' ->
      HeapBalanced prog H S (.makeCtor mn tag fs ty) H' S
  | ctorTag {H S t mn} :
      HeapReadAtom prog H S t ->
      HeapBalanced prog H S (.ctorTag t mn) H S
  | ctorProj {H S t mn tag idx ty} :
      HeapReadProjField prog H S t (.ctor tag idx) ->
      HeapBalanced prog H S (.ctorProj t mn tag idx ty) H S
  | makeArray {H H' S elems et} :
      HeapConsumeAtoms prog H S elems H' ->
      HeapBalanced prog H S (.makeArray elems et) H' S
  | arraySet {H H1 H2 S arr idx val et} :
      HeapConsumeAtom prog H S arr H1 ->
      HeapConsumeAtom prog H1 S val H2 ->
      HeapBalanced prog H S (.arraySet arr idx val et) H2 S
  | arraySwap {H H' S arr i j et} :
      HeapConsumeAtom prog H S arr H' ->
      HeapBalanced prog H S (.arraySwap arr i j et) H' S
  | borrowVal {H S t ty} :
      HeapReadWholeAtom prog H S t ->
      HeapBalanced prog H S (.borrowVal t ty) H S
  | takeOwned {H H' S S' t ty} :
      HeapConsumeSlotOrOwned H S t H' S' ->
      HeapBalanced prog H S (.takeOwned t ty) H' S'
  | cloneVal {H S t ty} :
      HeapReadWholeAtom prog H S t ->
      HeapBalanced prog H S (.cloneVal t ty) H S
  | dropVal {H H' S S' t ty} :
      HeapConsumeSlotOrOwned H S t H' S' ->
      HeapBalanced prog H S (.dropVal t ty) H' S'
  | freeShallow {H H' S t} :
      HeapConsumeAtomUncond H t H' ->
      HeapBalanced prog H S (.freeShallow t) H' S
  | trap {H H' S S' r ty} :
      HeapBalanced prog H S (.trap r ty) H' S'
  | letVal {H H1 H2 S S1 S2 name ty rhs body} :
      HeapBalanced prog H S rhs H1 S1 ->
      ((prog.needsDrop ty = true ∨ ty.isBorrow = true) -> freshBinderForState H1 S1 name) ->
      HeapBalanced prog (if prog.needsDrop ty then name :: H1 else H1)
        (bindSlotIfProj H1 S1 name ty rhs) body H2 S2 ->
      HeapBalanced prog H S (.letVal name ty rhs body) H2 S2
  | caseBool {H H' S S1 S2 S' s onT onF ty} :
      HeapBalanced prog H S onT H' S1 ->
      HeapBalanced prog H S onF H' S2 ->
      slotStateValidJoin S S' S1 ->
      slotStateValidJoin S S' S2 ->
      HeapBalanced prog H S (.caseBool s onT onF ty) H' S'
  | caseInt {H H' S Sdef S' s brs defBr ty} (Sbrs : Int × CoreExpr -> SlotState) :
      (∀ k br, (k, br) ∈ brs -> HeapBalanced prog H S br H' (Sbrs (k, br))) ->
      (∀ k br, (k, br) ∈ brs -> slotStateValidJoin S S' (Sbrs (k, br))) ->
      HeapBalanced prog H S defBr H' Sdef ->
      slotStateValidJoin S S' Sdef ->
      HeapBalanced prog H S (.caseInt s brs defBr ty) H' S'

private theorem slotIsValid_nil (S : SlotState) (c : SlotCap) :
    slotIsValid [] S c = false := by
  simp [slotIsValid]

private theorem slotStateValidJoin_refl {S_in S : SlotState}
    (hSub : ∀ c ∈ S_in.slots, c ∈ S.slots) : slotStateValidJoin S_in S S :=
  ⟨hSub, fun _ h => h, fun _ h => h⟩

private theorem needsDrop_implies_not_borrow (prog : CoreProgram) (t : Ty)
    (h : prog.needsDrop t = true) : t.isBorrow = false := by
  cases t with
  | borrow _ =>
    unfold CoreProgram.needsDrop tyNeedsDrop tyNeedsDrop.go at h
    cases h
  | int | byte | float | bool | char | string | unit | console | file
  | array _ | arena _ | tuple _ | adt _ | record _ | fn _ _ => rfl

private theorem resolveSlotTarget_noRet (H : List String) (S : SlotState) (t : Atom)
    (owner : String) (path : List FieldStep) (cc : Bool)
    (hNoRetH : ∀ n ∈ H, notRetName n)
    (hNoRetS : noRetInState S)
    (hRes : resolveSlotTarget H S t = some (owner, path, cc)) : notRetName owner := by
  cases t with
  | var vn vt =>
    unfold resolveSlotTarget at hRes
    cases hC : H.contains vn with
    | true =>
      simp only [hC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRes
      rcases hRes with ⟨rfl, _, _⟩
      exact hNoRetH vn (List.contains_iff_mem.mp hC)
    | false =>
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at hRes
      cases hF : S.slots.find? (fun c => c.slotName == vn) with
      | none => simp [hF] at hRes
      | some c =>
        simp only [hF, Option.some.injEq, Prod.mk.injEq] at hRes
        rcases hRes with ⟨rfl, _, _⟩
        exact (hNoRetS.1 c (List.mem_of_find?_eq_some hF)).2
  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit =>
    simp [resolveSlotTarget] at hRes

private theorem noRetInState_bindSlotIfProj (H : List String) (S : SlotState)
    (name : String) (ty : Ty) (rhs : CoreExpr)
    (hNoRetH : ∀ n ∈ H, notRetName n)
    (hNoRetS : noRetInState S) :
    noRetInState (bindSlotIfProj H S name ty rhs) := by
  have hClean : ∀ c ∈ S.slots.filter (fun c => c.slotName != name),
      notRetName c.slotName ∧ notRetName c.rootOwner := fun c hc =>
    hNoRetS.1 c (List.mem_filter.mp hc).1
  unfold bindSlotIfProj
  split
  · rename_i hCond
    have hNotRetName : notRetName name := by
      have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCond).1).2
      have hNe : name.toList.take 5 ≠ ['_', 'r', 'e', 't', '_'] := by
        intro heq; simp [heq] at h1
      exact notRetName_of_ne_ret_prefix hNe
    cases rhs with
    | recordProj t _ i _ | tupleProj t i _ | ctorProj t _ tag i _ | borrowVal t _ =>
      dsimp only
      cases hRes : resolveSlotTarget H S t with
      | none => exact ⟨hClean, hNoRetS.2⟩
      | some triple =>
        rcases triple with ⟨owner, basePath, cc⟩
        refine ⟨?_, hNoRetS.2⟩
        intro c hc
        cases hc with
        | head => exact ⟨hNotRetName, resolveSlotTarget_noRet H S t owner basePath cc hNoRetH hNoRetS hRes⟩
        | tail _ ht => exact hClean c ht
    | atom a =>
      dsimp only
      cases a with
      | var v _ =>
        dsimp only
        split
        · exact ⟨hClean, hNoRetS.2⟩
        · cases hF : S.slots.find? (fun c => c.slotName == v) with
          | none => exact ⟨hClean, hNoRetS.2⟩
          | some c0 =>
            refine ⟨?_, hNoRetS.2⟩
            intro c hc
            cases hc with
            | head => exact ⟨hNotRetName, (hNoRetS.1 c0 (List.mem_of_find?_eq_some hF)).2⟩
            | tail _ ht => exact hClean c ht
      | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit =>
        exact ⟨hClean, hNoRetS.2⟩
    | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
    | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | makeRecord _ _ _
    | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _ | ctorTag _ _ | makeArray _ _
    | arraySet _ _ _ _ | arraySwap _ _ _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _
    | freeShallow _ | letVal _ _ _ _ | caseBool _ _ _ _ | caseInt _ _ _ _ | trap _ _ =>
      dsimp only
      exact ⟨hClean, hNoRetS.2⟩
  · exact hNoRetS

private theorem noRetInState_slotOrOwned {H H' : List String} {S S' : SlotState} {a : Atom}
    (hNoRetS : noRetInState S)
    (hStep : HeapConsumeSlotOrOwned H S a H' S') :
    noRetInState S' := by
  cases a with
  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit =>
    rcases hStep with ⟨_, rfl⟩; exact hNoRetS
  | var vn vt =>
    rcases hStep with ⟨_, _, _, _, rfl⟩ | ⟨_, _, ⟨c, hcIn, _, _, _, _, rfl⟩⟩
    · exact hNoRetS
    · refine ⟨hNoRetS.1, ?_⟩
      intro cp hcp
      cases hcp with
      | head => exact (hNoRetS.1 c hcIn).2
      | tail _ ht => exact hNoRetS.2 cp ht

/-- Helper: removing a single element from a `LiveSet` maps `Prod.fst` identically to `List.filter`. -/
theorem map_fst_removeLive (name : String) (live : LiveSet) :
    (removeLive name live).map Prod.fst = (live.map Prod.fst).filter (· != name) := by
  unfold removeLive
  induction live with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, t⟩
    simp only [List.filter_cons, List.map_cons]
    split
    · simp only [List.map_cons, ih]
    · exact ih

theorem list_filter_comm {α : Type} (xs : List α) (p q : α -> Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

theorem list_filter_not_mem {xs : List String} {x : String} (hNot : x ∉ xs) :
    xs.filter (· != x) = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hNe : a ≠ x := fun heq => hNot (heq ▸ List.Mem.head _)
    have hBne : (a != x) = true := bne_iff_ne.mpr hNe
    have hNotRest : x ∉ rest := fun hm => hNot (List.Mem.tail _ hm)
    simp [hBne, ih hNotRest]

theorem list_filter_true {α : Type} (xs : List α) : xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons a r ih => simp [ih]

theorem nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨haNot, hrNd⟩
    simp only [List.reverse_cons]
    rw [List.nodup_append]
    refine ⟨ih hrNd, by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact haNot (List.mem_reverse.mp hx)

private theorem filter_remove_one (H : List String) (dn : String) (dt : Ty) (rest : LiveSet) :
    (H.filter (fun n => !(rest.any (·.1 == n)))).filter (· != dn) =
    H.filter (fun n => !(((dn, dt) :: rest).any (·.1 == n))) := by
  induction H with
  | nil => rfl
  | cons a r ihr =>
    simp only [List.filter_cons, List.any_cons, Bool.not_or]
    by_cases had : (dn == a) = true
    · have hEq : dn = a := beq_iff_eq.mp had
      subst hEq
      cases rest.any (·.1 == dn) <;> simp [ihr]
    · have hNe : a ≠ dn := fun heq => by subst heq; simp at had
      have hBne : (a != dn) = true := bne_iff_ne.mpr hNe
      cases rest.any (·.1 == a) <;> simp [had, hBne, ihr]

/-- Removing each element of `drops` sequentially from `H` via `emitDropChain` requires every
    dropped name to be live, distinct, non-borrow, and free of partially-consumed child fields
    (zero double-free!), leaving `H \ drops` and `S` intact for `k`. -/
theorem heapBalanced_emitDropChain (prog : CoreProgram) (drops : LiveSet) (k : CoreExpr)
    (uid : Nat) (H H_out : List String) (S S_out : SlotState)
    (hSub : ∀ n ∈ drops.map Prod.fst, n ∈ H)
    (hNodup : (drops.map Prod.fst).Nodup)
    (hDropsND : LiveAllNeedsDrop prog drops)
    (hDropsWhole : noConsumedIn drops S)
    (hK : HeapBalanced prog (H.filter (fun n => !(drops.any (·.1 == n)))) S k H_out S_out) :
    HeapBalanced prog H S (emitDropChain drops k uid).1 H_out S_out := by
  induction drops generalizing k uid H S S_out with
  | nil =>
    simp only [emitDropChain, List.foldl_nil]
    simpa [List.any_nil, list_filter_true] using hK
  | cons p rest ih =>
    rcases p with ⟨dn, dt⟩
    unfold emitDropChain
    simp only [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases hNodup with ⟨hdNotRest, hRestNodup⟩
    apply ih (.letVal s!"_drp_{uid}" .unit (.dropVal (.var dn dt) dt) k) (uid + 1) H S S_out
    · intro x hx; exact hSub x (List.Mem.tail _ hx)
    · exact hRestNodup
    · intro q hq; exact hDropsND q (List.Mem.tail _ hq)
    · intro x hx; exact hDropsWhole x (List.Mem.tail _ hx)
    · have hDnInH : dn ∈ H := hSub dn (List.Mem.head _)
      have hDnStillIn : dn ∈ H.filter (fun n => !(rest.any (·.1 == n))) := by
        apply List.mem_filter.mpr
        refine ⟨hDnInH, ?_⟩
        cases hany : rest.any (·.1 == dn) with
        | false => rfl
        | true =>
          rcases List.any_eq_true.mp hany with ⟨⟨rn, rt⟩, hrIn, hrEq⟩
          have heq : rn = dn := beq_iff_eq.mp hrEq
          subst heq
          exact absurd (List.mem_map.mpr ⟨(rn, rt), hrIn, rfl⟩) hdNotRest
      have hDtNotBorrow : dt.isBorrow = false :=
        needsDrop_implies_not_borrow prog dt (hDropsND (dn, dt) (List.Mem.head _))
      have hDnWhole : noConsumedFields S dn := hDropsWhole dn (List.Mem.head _)
      have hDropStep : HeapBalanced prog (H.filter (fun n => !(rest.any (·.1 == n)))) S
          (.dropVal (.var dn dt) dt)
          ((H.filter (fun n => !(rest.any (·.1 == n)))).filter (· != dn)) S :=
        .dropVal (Or.inl ⟨hDtNotBorrow, hDnStillIn, hDnWhole, rfl, rfl⟩)
      have hUnitNoDrop : prog.needsDrop .unit = false := rfl
      refine .letVal hDropStep (fun h => by rcases h with h | h <;> cases h) ?_
      simp only [hUnitNoDrop, Bool.false_eq_true, ↓reduceIte, bindSlotIfProj, Ty.isBorrow]
      rw [filter_remove_one]
      exact hK

private theorem heapBalanced_wrapDropsAtExit_nonAtom (prog : CoreProgram) (drops : LiveSet)
    (other : CoreExpr) (uid : Nat) (H_in H_mid : List String) (S_in S_mid : SlotState)
    (hExpr : HeapBalanced prog H_in S_in other H_mid S_mid)
    (hNoRetSmid : noRetInState S_mid)
    (hDropsSub : ∀ n ∈ drops.map Prod.fst, n ∈ H_mid)
    (hRevNodup : (drops.reverse.map Prod.fst).Nodup)
    (hRevND : LiveAllNeedsDrop prog drops.reverse)
    (hRevWhole : noConsumedIn drops.reverse S_mid)
    (hAnyRev : ∀ n, drops.reverse.any (·.1 == n) = drops.any (·.1 == n))
    (hFreshRet : s!"_ret_{uid}" ∉ H_mid) :
    let resTy := other.ty
    let retName := s!"_ret_{uid}"
    HeapBalanced prog H_in S_in
      (.letVal retName resTy other (emitDropChain drops.reverse (.atom (.var retName resTy)) (uid + 1)).1)
      (H_mid.filter (fun n => !(drops.any (·.1 == n)))) S_mid := by
  intro resTy retName
  have hRetFreshState : freshBinderForState H_mid S_mid retName := by
    refine ⟨hFreshRet, ?_, ?_⟩
    · intro c hc
      have hnr := hNoRetSmid.1 c hc
      exact ⟨fun heq => hnr.1 ⟨uid, heq⟩, fun heq => hnr.2 ⟨uid, heq⟩⟩
    · intro cp hcp heq
      exact hNoRetSmid.2 cp hcp ⟨uid, heq⟩
  refine .letVal hExpr (fun _ => hRetFreshState) ?_
  have hRetNotDrop : retName ∉ drops.map Prod.fst := fun hm => hFreshRet (hDropsSub retName hm)
  have hRetAnyFalse : drops.reverse.any (·.1 == retName) = false := by
    rw [hAnyRev]
    cases hany : drops.any (·.1 == retName) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hany with ⟨⟨dn, dt⟩, hdIn, hdEq⟩
      have heq : dn = retName := beq_iff_eq.mp hdEq
      exact absurd (List.mem_map.mpr ⟨(dn, dt), hdIn, heq⟩) hRetNotDrop
  have hRetWhole : noConsumedFields S_mid retName := fun p hp => hRetFreshState.2.2 (retName, p) hp rfl
  have hRetNotDead : ∀ Hx, atomNotDeadSlot Hx S_mid (.var retName resTy) := fun _ c hc heq =>
    absurd heq (hRetFreshState.2.1 c hc).1
  cases hND : prog.needsDrop resTy with
  | true =>
    simp only [↓reduceIte]
    have hBindEq : bindSlotIfProj H_mid S_mid retName resTy other = S_mid := by
      unfold bindSlotIfProj
      have hNotB : resTy.isBorrow = false := needsDrop_implies_not_borrow prog resTy hND
      simp [hNotB]
    rw [hBindEq]
    have hSubCons : ∀ n ∈ drops.reverse.map Prod.fst, n ∈ retName :: H_mid := by
      intro n hn
      rw [List.map_reverse, List.mem_reverse] at hn
      exact List.Mem.tail _ (hDropsSub n hn)
    apply heapBalanced_emitDropChain prog drops.reverse (.atom (.var retName resTy))
      (uid + 1) (retName :: H_mid) _ S_mid S_mid hSubCons hRevNodup hRevND hRevWhole
    apply HeapBalanced.atom
    refine ⟨hRetNotDead _, ?_⟩
    simp only [hND, ↓reduceIte, List.filter_cons, hRetAnyFalse, Bool.not_false]
    refine ⟨List.Mem.head _, hRetWhole, ?_⟩
    have hRetNotMid : retName ∉ H_mid.filter (fun n => !(drops.any (·.1 == n))) :=
      fun hm => hFreshRet (List.mem_filter.mp hm).1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hAnyRev]
    exact (list_filter_not_mem hRetNotMid).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hBindEq : bindSlotIfProj H_mid S_mid retName resTy other = S_mid := by
      unfold bindSlotIfProj
      have hIsRet : (retName.toList.take 5 == ['_', 'r', 'e', 't', '_']) = true := by
        have hL : retName.toList = '_' :: 'r' :: 'e' :: 't' :: '_' :: (toString uid).toList := by
          change ("_ret_" ++ toString uid).toList = _
          rw [String.toList_append]; rfl
        rw [hL]; rfl
      simp [hIsRet]
    rw [hBindEq]
    have hSubMid : ∀ n ∈ drops.reverse.map Prod.fst, n ∈ H_mid := by
      intro n hn
      rw [List.map_reverse, List.mem_reverse] at hn
      exact hDropsSub n hn
    apply heapBalanced_emitDropChain prog drops.reverse (.atom (.var retName resTy))
      (uid + 1) H_mid _ S_mid S_mid hSubMid hRevNodup hRevND hRevWhole
    apply HeapBalanced.atom
    refine ⟨hRetNotDead _, ?_⟩
    simp only [hND, Bool.false_eq_true, ↓reduceIte, hAnyRev]

/-- Wrapping `expr` with `wrapDropsAtExit drops expr uid` drops every handle in `drops` once
    (requiring every dropped handle to be live, distinct, non-borrow, and free of consumed child
    fields, and ensuring any returned `.atom` is neither dropped nor a borrow of a dropped owner)
    and leaves `H_out \ drops` and `S_mid` intact! -/
theorem heapBalanced_wrapDropsAtExit (prog : CoreProgram) (drops : LiveSet) (expr : CoreExpr)
    (uid : Nat) (H_in H_mid : List String) (S_in S_mid : SlotState)
    (hNoRetSmid : noRetInState S_mid)
    (hExpr : HeapBalanced prog H_in S_in expr H_mid S_mid)
    (hDropsSub : ∀ n ∈ drops.map Prod.fst, n ∈ H_mid)
    (hDropsNodup : (drops.map Prod.fst).Nodup)
    (hDropsND : LiveAllNeedsDrop prog drops)
    (hDropsWhole : noConsumedIn drops S_mid)
    (hFreshRet : s!"_ret_{uid}" ∉ H_mid)
    (hAtomDisj : ∀ a, expr = .atom a ->
      atomNotDeadSlot (H_in.filter (fun n => !(drops.any (·.1 == n)))) S_in a ∧
      match a with
      | .var n t => prog.needsDrop t = true -> n ∉ drops.map Prod.fst
      | _ => True) :
    HeapBalanced prog H_in S_in (wrapDropsAtExit drops expr uid).1
      (H_mid.filter (fun n => !(drops.any (·.1 == n)))) S_mid := by
  unfold wrapDropsAtExit
  split
  · rename_i hEmpty
    cases drops with
    | nil => simpa [List.any_nil, list_filter_true] using hExpr
    | cons _ _ => simp at hEmpty
  · have hRevNodup : (drops.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]; exact nodup_reverse hDropsNodup
    have hRevND : LiveAllNeedsDrop prog drops.reverse := fun p hp =>
      hDropsND p (List.mem_reverse.mp hp)
    have hRevWhole : noConsumedIn drops.reverse S_mid := by
      intro n hn
      rw [List.map_reverse, List.mem_reverse] at hn
      exact hDropsWhole n hn
    have hAnyRev : ∀ n, drops.reverse.any (·.1 == n) = drops.any (·.1 == n) := by
      intro n
      cases h1 : drops.reverse.any (·.1 == n) with
      | true =>
        rcases List.any_eq_true.mp h1 with ⟨x, hx, hEq⟩
        exact (List.any_eq_true.mpr ⟨x, List.mem_reverse.mp hx, hEq⟩).symm
      | false =>
        cases h2 : drops.any (·.1 == n) with
        | false => rfl
        | true =>
          rcases List.any_eq_true.mp h2 with ⟨x, hx, hEq⟩
          have : drops.reverse.any (·.1 == n) = true :=
            List.any_eq_true.mpr ⟨x, List.mem_reverse.mpr hx, hEq⟩
          rw [h1] at this; cases this
    cases expr with
    | atom a =>
      dsimp only
      cases hExpr with
      | atom hCons =>
        have hSubIn : ∀ n ∈ drops.reverse.map Prod.fst, n ∈ H_in := by
          intro n hn
          rw [List.map_reverse, List.mem_reverse] at hn
          have hnMid := hDropsSub n hn
          cases a with
          | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit =>
            rw [← hCons.2]; exact hnMid
          | var vn vt =>
            have hC2 := hCons.2
            cases hND : prog.needsDrop vt with
            | true =>
              simp only [hND, ↓reduceIte] at hC2
              rcases hC2 with ⟨_, _, rfl⟩
              exact (List.mem_filter.mp hnMid).1
            | false =>
              simp only [hND, Bool.false_eq_true, ↓reduceIte] at hC2
              rw [← hC2]; exact hnMid
        apply heapBalanced_emitDropChain prog drops.reverse (.atom a) uid H_in _ S_in S_in
          hSubIn hRevNodup hRevND hRevWhole
        apply HeapBalanced.atom
        have hAD := hAtomDisj a rfl
        refine ⟨?_, ?_⟩
        · simpa [hAnyRev] using hAD.1
        · cases a with
          | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit =>
            have hC2 := hCons.2; subst hC2; simp only [hAnyRev]
          | var vn vt =>
            have hC2 := hCons.2
            cases hND : prog.needsDrop vt with
            | true =>
              simp only [hND, ↓reduceIte] at hC2 ⊢
              rcases hC2 with ⟨hVnIn, hVnWhole, rfl⟩
              have hVnNotDrop : vn ∉ drops.map Prod.fst := hAD.2 hND
              have hVnInFilt : vn ∈ H_in.filter (fun n => !(drops.reverse.any (·.1 == n))) := by
                apply List.mem_filter.mpr
                refine ⟨hVnIn, ?_⟩
                rw [hAnyRev]
                cases hany : drops.any (·.1 == vn) with
                | false => rfl
                | true =>
                  rcases List.any_eq_true.mp hany with ⟨⟨dn, dt⟩, hdIn, hdEq⟩
                  have heq : dn = vn := beq_iff_eq.mp hdEq
                  subst heq
                  exact absurd (List.mem_map.mpr ⟨(dn, dt), hdIn, rfl⟩) hVnNotDrop
              refine ⟨hVnInFilt, hVnWhole, ?_⟩
              simp only [hAnyRev]
              exact list_filter_comm H_in _ _
            | false =>
              simp only [hND, Bool.false_eq_true, ↓reduceIte] at hC2 ⊢
              subst hC2
              simp only [hAnyRev]
    | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
    | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
    | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
    | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _
    | letVal _ _ _ _ | caseBool _ _ _ _ | caseInt _ _ _ _ | trap _ _ =>
      exact heapBalanced_wrapDropsAtExit_nonAtom prog drops _ uid H_in H_mid S_in S_mid
        hExpr hNoRetSmid hDropsSub hRevNodup hRevND hRevWhole hAnyRev hFreshRet

/-! Expression depth helper ensuring `insertDropsExpr` does not exhaust fuel. -/
mutual
  def exprBranchesDepth : List (Int × CoreExpr) -> Nat
    | [] => 0
    | (_, e) :: rest => Nat.max (exprDepth e) (exprBranchesDepth rest)

  def exprDepth : CoreExpr -> Nat
    | .letVal _ _ rhs body => 1 + Nat.max (exprDepth rhs) (exprDepth body)
    | .caseBool _ t f _ => 1 + Nat.max (exprDepth t) (exprDepth f)
    | .caseInt _ brs defBr _ => 1 + Nat.max (exprBranchesDepth brs) (exprDepth defBr)
    | _ => 1
end

private theorem bindSlotIfProj_insertDropsExpr (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (rhs : CoreExpr) (H1 : List String) (S1 : SlotState)
    (name : String) (ty : Ty)
    (hDepth : exprDepth rhs ≤ fuel)
    (hNoDiv : (insertDropsExpr fuel prog liveIn uid rhs).2.2.1 = false) :
    bindSlotIfProj H1 S1 name ty (insertDropsExpr fuel prog liveIn uid rhs).1 =
    bindSlotIfProj H1 S1 name ty rhs := by
  cases fuel with
  | zero => cases rhs <;> simp [exprDepth] at hDepth
  | succ f' =>
    cases rhs with
    | recordProj _ _ _ _ | tupleProj _ _ _ | ctorProj _ _ _ _ _ | borrowVal _ _ | atom _
    | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _
    | callForeign _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _
    | makeRecord _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _ | ctorTag _ _
    | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
      unfold insertDropsExpr; rfl
    | letVal n t r b =>
      unfold insertDropsExpr at hNoDiv ⊢; dsimp only at hNoDiv ⊢
      cases hR : insertDropsExpr f' prog liveIn uid r with
      | mk r' restR =>
        rcases restR with ⟨lR, dR, u1⟩
        rw [hR] at hNoDiv; dsimp only at hNoDiv ⊢
        cases dR with
        | true => simp only [↓reduceIte] at hNoDiv; cases hNoDiv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hB : insertDropsExpr f' prog (if prog.needsDrop t then (n, t) :: lR else lR) u1 b with
          | mk b' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            dsimp only
            cases dB with
            | true => simp [bindSlotIfProj]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              split <;> simp [bindSlotIfProj]
    | caseBool s onT onF t =>
      unfold insertDropsExpr; dsimp only
      cases insertDropsExpr f' prog liveIn uid onT with
      | mk t' restT =>
        rcases restT with ⟨lT, dT, u1⟩
        cases insertDropsExpr f' prog liveIn u1 onF with
        | mk f'' restF =>
          rcases restF with ⟨lF, dF, u2⟩
          dsimp only
          cases dT <;> cases dF <;> simp [bindSlotIfProj]
    | caseInt s brs defBr t =>
      unfold insertDropsExpr; dsimp only
      cases insertDropsBranches f' prog liveIn uid brs with
      | mk proc u1 =>
        cases insertDropsExpr f' prog liveIn u1 defBr with
        | mk def' restDef =>
          rcases restDef with ⟨lDef, dDef, u2⟩
          dsimp only
          split <;> simp [bindSlotIfProj]

/-! Static affine validity of an input `CoreExpr` before drop insertion (established by
    `Ownership.lean` + `Lower.lean` fresh naming): every consumed owned atom is live with zero
    partially-consumed child fields, every tracked borrow read/consume/return is non-dead, every
    drop-requiring or `.borrow` `letVal` binder satisfies `freshBinderForState`, no `_ret_*` name
    is live, and no container dropped implicitly at exit has partially-consumed child fields or
    live returned borrows pointing into it. -/
mutual
  def AffineValidBranches (prog : CoreProgram) (liveIn : LiveSet) (S : SlotState)
      (S_out : SlotState) : List (Int × CoreExpr) -> Prop
    | [] => True
    | (_, br) :: rest =>
      (∃ Sbr, AffineValid prog liveIn S br Sbr ∧ slotStateValidJoin S S_out Sbr ∧
        ∀ fuel uid, exprDepth br ≤ fuel ->
          let r := insertDropsExpr fuel prog liveIn uid br
          r.2.2.1 = false ->
            noConsumedIn r.2.1 Sbr ∧
            ∀ a, r.1 = .atom a -> ∀ extra : LiveSet,
              (∀ n ∈ extra.map Prod.fst, n ∈ r.2.1.map Prod.fst) ->
              atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a) ∧
      AffineValidBranches prog liveIn S S_out rest

  def AffineValid (prog : CoreProgram) (liveIn : LiveSet) (S : SlotState) :
      CoreExpr -> SlotState -> Prop
    | .atom a, S_out =>
      HeapConsumeAtom prog (liveIn.map Prod.fst) S a ((consumeAtom prog liveIn a).map Prod.fst) ∧
      S_out = S ∧
      match a with
      | .var n t => n ∈ liveIn.map Prod.fst -> prog.needsDrop t = true
      | _ => True
    | .stringLit _, S_out => S_out = S
    | .trap _ _, _ => True
    | .tupleProj t idx _, S_out =>
      HeapReadProjField prog (liveIn.map Prod.fst) S t (.tuple idx) ∧ S_out = S
    | .recordProj t _ idx _, S_out =>
      HeapReadProjField prog (liveIn.map Prod.fst) S t (.record idx) ∧ S_out = S
    | .ctorProj t _ tag idx _, S_out =>
      HeapReadProjField prog (liveIn.map Prod.fst) S t (.ctor tag idx) ∧ S_out = S
    | .ctorTag t _, S_out =>
      HeapReadAtom prog (liveIn.map Prod.fst) S t ∧ S_out = S
    | .borrowVal t _, S_out | .cloneVal t _, S_out =>
      HeapReadWholeAtom prog (liveIn.map Prod.fst) S t ∧ S_out = S
    | .unary _ arg _, S_out =>
      HeapConsumeAtom prog (liveIn.map Prod.fst) S arg ((consumeAtom prog liveIn arg).map Prod.fst) ∧
      S_out = S
    | .binary _ l r _, S_out =>
      let l1 := consumeAtom prog liveIn l
      HeapConsumeAtom prog (liveIn.map Prod.fst) S l (l1.map Prod.fst) ∧
      HeapConsumeAtom prog (l1.map Prod.fst) S r ((consumeAtom prog l1 r).map Prod.fst) ∧
      S_out = S
    | .callClosure cal args _, S_out =>
      HeapReadWholeAtom prog (liveIn.map Prod.fst) S cal ∧
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S args ((consumeAtoms prog liveIn args).map Prod.fst) ∧
      S_out = S
    | .callDirect _ args _, S_out | .callForeign _ args _, S_out | .makeClosure _ args _, S_out
    | .makeTuple args _, S_out | .makeRecord _ args _, S_out | .makeCtor _ _ args _, S_out
    | .makeArray args _, S_out =>
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S args ((consumeAtoms prog liveIn args).map Prod.fst) ∧
      S_out = S
    | .recordSetInPlace t _ _ v _, S_out =>
      let l1 := consumeAtom prog liveIn t
      HeapConsumeAtom prog (liveIn.map Prod.fst) S t (l1.map Prod.fst) ∧
      HeapConsumeAtom prog (l1.map Prod.fst) S v ((consumeAtom prog l1 v).map Prod.fst) ∧
      S_out = S
    | .arraySet arr _ val _, S_out =>
      let l1 := consumeAtom prog liveIn arr
      HeapConsumeAtom prog (liveIn.map Prod.fst) S arr (l1.map Prod.fst) ∧
      HeapConsumeAtom prog (l1.map Prod.fst) S val ((consumeAtom prog l1 val).map Prod.fst) ∧
      S_out = S
    | .arraySwap arr _ _ _, S_out =>
      HeapConsumeAtom prog (liveIn.map Prod.fst) S arr ((consumeAtom prog liveIn arr).map Prod.fst) ∧
      S_out = S
    | .takeOwned t _, S_out | .dropVal t _, S_out =>
      HeapConsumeSlotOrOwned (liveIn.map Prod.fst) S t ((consumeAtomUncond liveIn t).map Prod.fst) S_out
    | .freeShallow t, S_out =>
      HeapConsumeAtomUncond (liveIn.map Prod.fst) t ((consumeAtomUncond liveIn t).map Prod.fst) ∧
      S_out = S
    | .letVal name ty rhs body, S_out =>
      ∃ S1, AffineValid prog liveIn S rhs S1 ∧
      ∀ fuel uid, exprDepth rhs ≤ fuel ->
        let r := insertDropsExpr fuel prog liveIn uid rhs
        r.2.2.1 = false ->
        ((prog.needsDrop ty = true ∨ ty.isBorrow = true) -> freshBinderForState (r.2.1.map Prod.fst) S1 name) ∧
        notRetName name ∧
        (let lBodyIn := if prog.needsDrop ty then (name, ty) :: r.2.1 else r.2.1
         let S_body := bindSlotIfProj (r.2.1.map Prod.fst) S1 name ty rhs
         AffineValid prog lBodyIn S_body body S_out ∧
         (exprDepth body ≤ fuel ->
          let rb := insertDropsExpr fuel prog lBodyIn r.2.2.2 body
          rb.2.2.1 = false -> rb.2.1.any (fun (n, _) => n == name) = true ->
            prog.needsDrop ty = true ∧ noConsumedFields S_out name ∧
            ∀ a, rb.1 = .atom a ->
              atomNotDeadSlot ((lBodyIn.map Prod.fst).filter (fun n => !([(name, ty)].any (·.1 == n)))) S_body a))
    | .caseBool _ t f _, S_out =>
      ∃ S1 S2, AffineValid prog liveIn S t S1 ∧ AffineValid prog liveIn S f S2 ∧
        slotStateValidJoin S S_out S1 ∧ slotStateValidJoin S S_out S2 ∧
        noRetInState S_out ∧
        (∀ fuel uid, exprDepth t ≤ fuel -> exprDepth f ≤ fuel ->
          let rT := insertDropsExpr fuel prog liveIn uid t
          let rF := insertDropsExpr fuel prog liveIn rT.2.2.2 f
          rT.2.2.1 = false -> rF.2.2.1 = false ->
          let common := liveIn.filter fun (n, _) => rT.2.1.any (·.1 == n) && rF.2.1.any (·.1 == n)
          let extraT := rT.2.1.filter fun (n, _) => !(common.any (·.1 == n))
          let extraF := rF.2.1.filter fun (n, _) => !(common.any (·.1 == n))
          noConsumedIn extraT S1 ∧ noConsumedIn extraF S2 ∧
          (∀ a, rT.1 = .atom a -> atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extraT.any (·.1 == n)))) S a) ∧
          (∀ a, rF.1 = .atom a -> atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extraF.any (·.1 == n)))) S a))
    | .caseInt _ brs defBr _, S_out =>
      AffineValidBranches prog liveIn S S_out brs ∧
      noRetInState S_out ∧
      ∃ Sdef, AffineValid prog liveIn S defBr Sdef ∧ slotStateValidJoin S S_out Sdef ∧
        (∀ fuel uid, exprDepth defBr ≤ fuel ->
          let rD := insertDropsExpr fuel prog liveIn uid defBr
          rD.2.2.1 = false ->
            noConsumedIn rD.2.1 Sdef ∧
            ∀ a, rD.1 = .atom a -> ∀ extra : LiveSet,
              (∀ n ∈ extra.map Prod.fst, n ∈ rD.2.1.map Prod.fst) ->
              atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a)
end

theorem list_filter_sublist {α : Type} (xs : List α) (p : α -> Bool) :
    (xs.filter p).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a r ih =>
    simp only [List.filter_cons]
    split
    · exact .cons_cons a ih
    · exact .cons a ih

theorem sublist_map_filter_fst (ls : LiveSet) (p : String × Ty -> Bool) :
    ((ls.filter p).map Prod.fst).Sublist (ls.map Prod.fst) := by
  induction ls with
  | nil => exact .slnil
  | cons x r ih =>
    simp only [List.filter_cons, List.map_cons]
    split
    · exact .cons_cons x.1 ih
    · exact .cons x.1 ih

theorem sublist_filter_cons_elim {xs ys : List String} {a : String}
    (h : xs.Sublist (a :: ys)) :
    (xs.filter (· != a)).Sublist ys := by
  cases h with
  | cons _ h' => exact (list_filter_sublist xs _).trans h'
  | cons_cons _ h' =>
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact (list_filter_sublist _ _).trans h'

theorem sublist_eq_of_nodup {α : Type} {base l1 l2 : List α}
    (hNd : base.Nodup) (h1 : l1.Sublist base) (h2 : l2.Sublist base)
    (hMem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction base generalizing l1 l2 with
  | nil =>
    cases h1; cases h2; rfl
  | cons b bs ih =>
    rw [List.nodup_cons] at hNd
    rcases hNd with ⟨hbNot, hBsNd⟩
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hBsNd h1' h2' hMem
      | cons_cons _ h2' =>
        have hbIn1 : b ∈ l1 := (hMem b).mpr (List.Mem.head _)
        exact absurd (h1'.subset hbIn1) hbNot
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        have hbIn2 : b ∈ l2 := (hMem b).mp (List.Mem.head _)
        exact absurd (h2'.subset hbIn2) hbNot
      | cons_cons _ h2' =>
        congr 1
        apply ih hBsNd h1' h2'
        intro x
        constructor
        · intro hx
          have hx' : x ∈ b :: _ := (hMem x).mp (List.Mem.tail _ hx)
          cases hx' with
          | head => exact absurd (h1'.subset hx) hbNot
          | tail _ ht => exact ht
        · intro hx
          have hx' : x ∈ b :: _ := (hMem x).mpr (List.Mem.tail _ hx)
          cases hx' with
          | head => exact absurd (h2'.subset hx) hbNot
          | tail _ ht => exact ht

theorem consumeAtom_sublist (prog : CoreProgram) (live : LiveSet) (a : Atom) :
    ((consumeAtom prog live a).map Prod.fst).Sublist (live.map Prod.fst) := by
  cases a with
  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => exact List.Sublist.refl _
  | var vn vt =>
    simp only [consumeAtom]
    split
    · rw [map_fst_removeLive]; exact list_filter_sublist _ _
    · exact List.Sublist.refl _

theorem consumeAtomUncond_sublist (live : LiveSet) (a : Atom) :
    ((consumeAtomUncond live a).map Prod.fst).Sublist (live.map Prod.fst) := by
  cases a with
  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => exact List.Sublist.refl _
  | var vn _ =>
    simp only [consumeAtomUncond, map_fst_removeLive]; exact list_filter_sublist _ _

theorem consumeAtoms_sublist (prog : CoreProgram) (live : LiveSet) (args : List Atom) :
    ((consumeAtoms prog live args).map Prod.fst).Sublist (live.map Prod.fst) := by
  induction args generalizing live with
  | nil => exact List.Sublist.refl _
  | cons a rest ih =>
    simp only [consumeAtoms, List.foldl_cons]
    exact (ih (consumeAtom prog live a)).trans (consumeAtom_sublist prog live a)

/-- Unconditional Sublist Invariant: `liveOut.map Prod.fst` is ALWAYS a sublist of
    `liveIn.map Prod.fst` (so no local binding escapes, and `Nodup` + `notRetName` are preserved!). -/
theorem insertDropsExpr_liveOut_sublist (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (e : CoreExpr) :
    ((insertDropsExpr fuel prog liveIn uid e).2.1.map Prod.fst).Sublist (liveIn.map Prod.fst) := by
  induction fuel generalizing liveIn uid e with
  | zero => unfold insertDropsExpr; exact List.Sublist.refl _
  | succ f' ih =>
    cases e with
    | atom a => unfold insertDropsExpr; exact consumeAtom_sublist prog liveIn a
    | stringLit _ | tupleProj _ _ _ | recordProj _ _ _ _ | ctorTag _ _ | ctorProj _ _ _ _ _
    | borrowVal _ _ | cloneVal _ _ | trap _ _ => unfold insertDropsExpr; exact List.Sublist.refl _
    | unary _ arg _ => unfold insertDropsExpr; exact consumeAtom_sublist prog liveIn arg
    | binary _ l r _ =>
      unfold insertDropsExpr
      exact (consumeAtom_sublist prog _ r).trans (consumeAtom_sublist prog liveIn l)
    | callDirect _ args _ | callForeign _ args _ | makeClosure _ args _ | callClosure _ args _
    | makeTuple args _ | makeRecord _ args _ | makeCtor _ _ args _ | makeArray args _ =>
      unfold insertDropsExpr; exact consumeAtoms_sublist prog liveIn args
    | recordSetInPlace t _ _ v _ =>
      unfold insertDropsExpr
      exact (consumeAtom_sublist prog _ v).trans (consumeAtom_sublist prog liveIn t)
    | arraySet arr _ val _ =>
      unfold insertDropsExpr
      exact (consumeAtom_sublist prog _ val).trans (consumeAtom_sublist prog liveIn arr)
    | arraySwap arr _ _ _ =>
      unfold insertDropsExpr; exact consumeAtom_sublist prog liveIn arr
    | takeOwned t _ | dropVal t _ | freeShallow t =>
      unfold insertDropsExpr; exact consumeAtomUncond_sublist liveIn t
    | letVal name ty rhs body =>
      unfold insertDropsExpr; dsimp only
      have hR := ih liveIn uid rhs
      cases hRRes : insertDropsExpr f' prog liveIn uid rhs with
      | mk rhs' restR =>
        rcases restR with ⟨lR, dR, u1⟩
        rw [hRRes] at hR; dsimp only at hR
        cases dR with
        | true => simp only [↓reduceIte]; exact List.Sublist.refl _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          let lBodyIn := if prog.needsDrop ty then (name, ty) :: lR else lR
          have hB := ih lBodyIn u1 body
          cases hBRes : insertDropsExpr f' prog lBodyIn u1 body with
          | mk body' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            rw [hBRes] at hB; dsimp only at hB
            cases dB with
            | true => simp only [↓reduceIte]; exact hR
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [map_fst_removeLive]
              by_cases hND : prog.needsDrop ty = true
              · simp only [lBodyIn, hND, ↓reduceIte, List.map_cons] at hB
                exact (sublist_filter_cons_elim hB).trans hR
              · simp only [lBodyIn, hND] at hB
                exact ((list_filter_sublist _ _).trans hB).trans hR
    | caseBool _ t f _ =>
      unfold insertDropsExpr; dsimp only
      have hT := ih liveIn uid t
      cases hTRes : insertDropsExpr f' prog liveIn uid t with
      | mk t' restT =>
        rcases restT with ⟨lT, dT, u1⟩
        rw [hTRes] at hT; dsimp only at hT
        have hF := ih liveIn u1 f
        cases hFRes : insertDropsExpr f' prog liveIn u1 f with
        | mk f'' restF =>
          rcases restF with ⟨lF, dF, u2⟩
          rw [hFRes] at hF; dsimp only at hF
          cases dT <;> cases dF
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact sublist_map_filter_fst liveIn _
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hT
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hF
          · simp only [Bool.and_self, ↓reduceIte]; exact List.Sublist.refl _
    | caseInt _ brs defBr _ =>
      unfold insertDropsExpr; dsimp only
      split
      · exact List.Sublist.refl _
      · exact sublist_map_filter_fst liveIn _

/-- Helper: whenever `insertDropsExpr` returns `.atom (.var vn vt)` with `prog.needsDrop vt = true`,
    `vn` is NOT in `liveOut` (so `wrapDropsAtExit` never drops the returned variable!). -/
theorem insertDropsExpr_atom_not_in_liveOut (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (e : CoreExpr)
    (hDepth : exprDepth e ≤ fuel)
    (hNotDiv : (insertDropsExpr fuel prog liveIn uid e).2.2.1 = false) :
    ∀ a, (insertDropsExpr fuel prog liveIn uid e).1 = .atom a ->
      match a with
      | .var vn vt => prog.needsDrop vt = true -> vn ∉ (insertDropsExpr fuel prog liveIn uid e).2.1.map Prod.fst
      | _ => True := by
  cases fuel with
  | zero =>
    cases e <;> simp [exprDepth] at hDepth
  | succ f' =>
    cases e with
    | atom a0 =>
      intro a ha
      unfold insertDropsExpr at ha ⊢
      dsimp only at ha ⊢
      injection ha with haEq; subst haEq
      cases a0 with
      | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
      | var vn vt =>
        intro hND hMem
        simp only [consumeAtom, hND, ↓reduceIte, map_fst_removeLive] at hMem
        have := (List.mem_filter.mp hMem).2
        simp at this
    | letVal name ty rhs body =>
      intro a ha
      unfold insertDropsExpr at ha hNotDiv
      dsimp only at ha hNotDiv
      cases hRRes : insertDropsExpr f' prog liveIn uid rhs with
      | mk rhs' restR =>
        rcases restR with ⟨lR, dR, u1⟩
        rw [hRRes] at ha hNotDiv; dsimp only at ha hNotDiv
        cases dR with
        | true => simp at hNotDiv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ha hNotDiv
          cases hBRes : insertDropsExpr f' prog (if prog.needsDrop ty then (name, ty) :: lR else lR) u1 body with
          | mk body' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            rw [hBRes] at ha; dsimp only at ha
            cases dB <;> simp at ha
    | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
    | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
    | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
    | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
      intro a ha; unfold insertDropsExpr at ha; cases ha
    | caseBool _ _ _ _ =>
      intro a ha; unfold insertDropsExpr at ha; dsimp only at ha
      split at ha
      · cases ha
      · split at ha
        · cases ha
        · split at ha <;> cases ha
    | caseInt _ _ _ _ =>
      intro a ha; unfold insertDropsExpr at ha; dsimp only at ha
      split at ha <;> cases ha

/-- Helper: filtering a branch's `liveBr` by removing `extra = liveBr \ commonLive` produces
    EXACTLY `commonLive.map Prod.fst` when `commonLive ⊆ liveBr ⊆ liveIn` with `liveIn` `Nodup`. -/
theorem filter_extra_eq_common (liveIn liveBr commonLive : LiveSet)
    (hNdIn : (liveIn.map Prod.fst).Nodup)
    (hSubBr : (liveBr.map Prod.fst).Sublist (liveIn.map Prod.fst))
    (hSubCommon : (commonLive.map Prod.fst).Sublist (liveIn.map Prod.fst))
    (hCommonInBr : ∀ n ∈ commonLive.map Prod.fst, n ∈ liveBr.map Prod.fst) :
    let extra := liveBr.filter (fun (n, _) => !(commonLive.any (·.1 == n)))
    (liveBr.map Prod.fst).filter (fun n => !(extra.any (·.1 == n))) = commonLive.map Prod.fst := by
  intro extra
  have hSubL : ((liveBr.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))).Sublist (liveIn.map Prod.fst) :=
    (list_filter_sublist _ _).trans hSubBr
  apply sublist_eq_of_nodup hNdIn hSubL hSubCommon
  intro x
  constructor
  · intro hx
    rcases List.mem_filter.mp hx with ⟨hxBr, hxNotExtra⟩
    rcases List.mem_map.mp hxBr with ⟨⟨xn, xt⟩, hxPair, rfl⟩
    cases hAny : commonLive.any (·.1 == xn) with
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨⟨cn, ct⟩, hcIn, hcEq⟩
      have heq : cn = xn := beq_iff_eq.mp hcEq
      subst heq
      exact List.mem_map.mpr ⟨(cn, ct), hcIn, rfl⟩
    | false =>
      have hxInExtra : (xn, xt) ∈ extra :=
        List.mem_filter.mpr ⟨hxPair, by simp [hAny]⟩
      have hExTrue : extra.any (·.1 == xn) = true :=
        List.any_eq_true.mpr ⟨(xn, xt), hxInExtra, beq_self_eq_true _⟩
      simp [hExTrue] at hxNotExtra
  · intro hxCommon
    apply List.mem_filter.mpr
    refine ⟨hCommonInBr x hxCommon, ?_⟩
    cases hAny : extra.any (·.1 == x) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hAny with ⟨⟨en, et⟩, heIn, heEq⟩
      have heq : en = x := beq_iff_eq.mp heEq
      subst heq
      have hNotC := (List.mem_filter.mp heIn).2
      rcases List.mem_map.mp hxCommon with ⟨⟨cn, ct⟩, hcIn, rfl⟩
      have hcTrue : commonLive.any (·.1 == cn) = true :=
        List.any_eq_true.mpr ⟨(cn, ct), hcIn, beq_self_eq_true _⟩
      simp [hcTrue] at hNotC

private theorem consumeAtom_mem {prog : CoreProgram} {live : LiveSet} {a : Atom} {p : String × Ty}
    (hp : p ∈ consumeAtom prog live a) : p ∈ live := by
  cases a with
  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => exact hp
  | var vn vt =>
    simp only [consumeAtom] at hp
    split at hp
    · exact (List.mem_filter.mp hp).1
    · exact hp

private theorem consumeAtomUncond_mem {live : LiveSet} {a : Atom} {p : String × Ty}
    (hp : p ∈ consumeAtomUncond live a) : p ∈ live := by
  cases a with
  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => exact hp
  | var vn _ => exact (List.mem_filter.mp hp).1

private theorem consumeAtoms_mem {prog : CoreProgram} {live : LiveSet} {args : List Atom} {p : String × Ty}
    (hp : p ∈ consumeAtoms prog live args) : p ∈ live := by
  induction args generalizing live with
  | nil => exact hp
  | cons a rest ih =>
    simp only [consumeAtoms, List.foldl_cons] at hp
    exact consumeAtom_mem (ih hp)

/-- Unconditional Pair-Membership Invariant: every `(n, t)` pair in `liveOut` was already in
    `liveIn` (preserving `LiveAllNeedsDrop` automatically!). -/
theorem insertDropsExpr_liveOut_mem (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (e : CoreExpr) :
    ∀ p ∈ (insertDropsExpr fuel prog liveIn uid e).2.1, p ∈ liveIn := by
  induction fuel generalizing liveIn uid e with
  | zero => intro p hp; unfold insertDropsExpr at hp; exact hp
  | succ f' ih =>
    intro p hp
    cases e with
    | atom a => unfold insertDropsExpr at hp; exact consumeAtom_mem hp
    | stringLit _ | tupleProj _ _ _ | recordProj _ _ _ _ | ctorTag _ _ | ctorProj _ _ _ _ _
    | borrowVal _ _ | cloneVal _ _ | trap _ _ => unfold insertDropsExpr at hp; exact hp
    | unary _ arg _ => unfold insertDropsExpr at hp; exact consumeAtom_mem hp
    | binary _ l r _ =>
      unfold insertDropsExpr at hp
      exact consumeAtom_mem (consumeAtom_mem hp)
    | callDirect _ args _ | callForeign _ args _ | makeClosure _ args _ | callClosure _ args _
    | makeTuple args _ | makeRecord _ args _ | makeCtor _ _ args _ | makeArray args _ =>
      unfold insertDropsExpr at hp; exact consumeAtoms_mem hp
    | recordSetInPlace t _ _ v _ =>
      unfold insertDropsExpr at hp; exact consumeAtom_mem (consumeAtom_mem hp)
    | arraySet arr _ val _ =>
      unfold insertDropsExpr at hp; exact consumeAtom_mem (consumeAtom_mem hp)
    | arraySwap arr _ _ _ =>
      unfold insertDropsExpr at hp; exact consumeAtom_mem hp
    | takeOwned t _ | dropVal t _ | freeShallow t =>
      unfold insertDropsExpr at hp; exact consumeAtomUncond_mem hp
    | letVal name ty rhs body =>
      unfold insertDropsExpr at hp; dsimp only at hp
      have hR := ih liveIn uid rhs
      cases hRRes : insertDropsExpr f' prog liveIn uid rhs with
      | mk rhs' restR =>
        rcases restR with ⟨lR, dR, u1⟩
        rw [hRRes] at hp hR; dsimp only at hp hR
        cases dR with
        | true => simp only [↓reduceIte] at hp; exact hp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          let lBodyIn := if prog.needsDrop ty then (name, ty) :: lR else lR
          have hB := ih lBodyIn u1 body
          cases hBRes : insertDropsExpr f' prog lBodyIn u1 body with
          | mk body' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            rw [hBRes] at hp hB; dsimp only at hp hB
            cases dB with
            | true => simp only [↓reduceIte] at hp; exact hR p hp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hp
              rcases List.mem_filter.mp hp with ⟨hpB, hpNe⟩
              have hpIn := hB p hpB
              dsimp only [lBodyIn] at hpIn
              split at hpIn
              · cases hpIn with
                | head => simp at hpNe
                | tail _ ht => exact hR p ht
              · exact hR p hpIn
    | caseBool _ t f _ =>
      unfold insertDropsExpr at hp; dsimp only at hp
      have hT := ih liveIn uid t
      cases hTRes : insertDropsExpr f' prog liveIn uid t with
      | mk t' restT =>
        rcases restT with ⟨lT, dT, u1⟩
        rw [hTRes] at hp hT; dsimp only at hp hT
        have hF := ih liveIn u1 f
        cases hFRes : insertDropsExpr f' prog liveIn u1 f with
        | mk f'' restF =>
          rcases restF with ⟨lF, dF, u2⟩
          rw [hFRes] at hp hF; dsimp only at hp hF
          cases dT <;> cases dF
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
            exact (List.mem_filter.mp hp).1
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp; exact hT p hp
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hp; exact hF p hp
          · simp only [Bool.and_self, ↓reduceIte] at hp; exact hp
    | caseInt _ brs defBr _ =>
      unfold insertDropsExpr at hp; dsimp only at hp
      split at hp
      · exact hp
      · exact (List.mem_filter.mp hp).1

/-- **Main Heap-Balance Soundness Theorem (`insertDropsExpr_heap_balanced`):**
    For every affine-valid `CoreExpr` `e` with sufficient fuel (`exprDepth e ≤ fuel`), distinct
    drop-requiring entry handles `liveIn` (none named `_ret_*`), and `_ret_*`-free monotonic tree
    capability state `S`, `insertDropsExpr` produces `e'` such that:
    - If `div = true`: `e'` diverges safely (`∀ H_any S_any, HeapBalanced ...`).
    - If `div = false`: `e'` satisfies `HeapBalanced prog (liveIn.map Prod.fst) S e' (liveOut.map Prod.fst) S_out`
      AND preserves `noRetInState S_out` (**zero double-frees, zero alias double-frees, zero
      clone/borrow/proj/tag/return UAF, zero owned-or-borrow shadow double-frees, zero owner-name
      resurrection, zero borrow-param or `.borrowVal` drops, zero whole-drop after partial field
      drop, and zero leaks of local `letVal`s!**). -/
theorem insertDropsExpr_heap_balanced (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (S : SlotState) (uid : Nat) (e : CoreExpr) (S_out : SlotState)
    (hDepth : exprDepth e ≤ fuel)
    (hNd : (liveIn.map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ liveIn.map Prod.fst, notRetName n)
    (hAllND : LiveAllNeedsDrop prog liveIn)
    (hNoRetS : noRetInState S)
    (hAff : AffineValid prog liveIn S e S_out) :
    let res := insertDropsExpr fuel prog liveIn uid e
    if res.2.2.1 then
      ∀ (H_any : List String) (S_any : SlotState), ∃ S_end,
        (∀ c ∈ S_any.slots, c ∈ S_end.slots) ∧
        (∀ cp ∈ S_end.consumed, cp ∈ S_any.consumed) ∧
        HeapBalanced prog (liveIn.map Prod.fst) S res.1 H_any S_end
    else
      HeapBalanced prog (liveIn.map Prod.fst) S res.1 (res.2.1.map Prod.fst) S_out ∧
      noRetInState S_out := by
  induction fuel generalizing liveIn S uid e S_out with
  | zero =>
    cases e <;> simp [exprDepth] at hDepth
  | succ f' ih =>
    cases e with
    | atom a =>
      unfold insertDropsExpr; dsimp only
      rcases hAff with ⟨hC, rfl, _⟩
      exact ⟨.atom hC, hNoRetS⟩
    | stringLit _ =>
      unfold insertDropsExpr; dsimp only; subst hAff; exact ⟨.stringLit, hNoRetS⟩
    | unary _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.unary hC, hNoRetS⟩
    | binary _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨h1, h2, rfl⟩
      exact ⟨.binary h1 h2, hNoRetS⟩
    | callDirect _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.callDirect hC, hNoRetS⟩
    | callForeign _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.callForeign hC, hNoRetS⟩
    | makeClosure _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.makeClosure hC, hNoRetS⟩
    | callClosure _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, hC, rfl⟩
      exact ⟨.callClosure hR hC, hNoRetS⟩
    | makeTuple _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.makeTuple hC, hNoRetS⟩
    | tupleProj _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl⟩
      exact ⟨.tupleProj hR, hNoRetS⟩
    | makeRecord _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.makeRecord hC, hNoRetS⟩
    | recordProj _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl⟩
      exact ⟨.recordProj hR, hNoRetS⟩
    | recordSetInPlace _ _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨h1, h2, rfl⟩
      exact ⟨.recordSetInPlace h1 h2, hNoRetS⟩
    | makeCtor _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.makeCtor hC, hNoRetS⟩
    | ctorTag _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl⟩
      exact ⟨.ctorTag hR, hNoRetS⟩
    | ctorProj _ _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl⟩
      exact ⟨.ctorProj hR, hNoRetS⟩
    | makeArray _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.makeArray hC, hNoRetS⟩
    | arraySet _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨h1, h2, rfl⟩
      exact ⟨.arraySet h1 h2, hNoRetS⟩
    | arraySwap _ _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.arraySwap hC, hNoRetS⟩
    | borrowVal _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl⟩
      exact ⟨.borrowVal hR, hNoRetS⟩
    | takeOwned _ _ =>
      unfold insertDropsExpr; dsimp only
      exact ⟨.takeOwned hAff, noRetInState_slotOrOwned hNoRetS hAff⟩
    | cloneVal _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl⟩
      exact ⟨.cloneVal hR, hNoRetS⟩
    | dropVal _ _ =>
      unfold insertDropsExpr; dsimp only
      exact ⟨.dropVal hAff, noRetInState_slotOrOwned hNoRetS hAff⟩
    | freeShallow _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl⟩
      exact ⟨.freeShallow hC, hNoRetS⟩
    | trap _ _ =>
      unfold insertDropsExpr; dsimp only
      intro H_any S_any
      exact ⟨{ slots := S_any.slots, consumed := [] }, fun _ h => h, (fun _ h => by cases h), .trap⟩
    | letVal name ty rhs body =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthR : exprDepth rhs ≤ f' := by split at hDepth <;> omega
      have hDepthB : exprDepth body ≤ f' := by split at hDepth <;> omega
      rcases hAff with ⟨S1, hAffR, hAffBodyFn⟩
      unfold insertDropsExpr; dsimp only
      have hR := ih liveIn S uid rhs S1 hDepthR hNd hNoRet hAllND hNoRetS hAffR
      have hSubR := insertDropsExpr_liveOut_sublist f' prog liveIn uid rhs
      have hMemR := insertDropsExpr_liveOut_mem f' prog liveIn uid rhs
      cases hRRes : insertDropsExpr f' prog liveIn uid rhs with
      | mk rhs' restR =>
        rcases restR with ⟨lR, dR, u1⟩
        rw [hRRes] at hR hSubR hMemR; dsimp only at hR hSubR hMemR
        cases dR with
        | true =>
          simp only [↓reduceIte] at hR ⊢
          exact hR
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hR ⊢
          rcases hR with ⟨hR_HB, hNoRetS1⟩
          have hAff2 := hAffBodyFn f' uid hDepthR (by rw [hRRes])
          rw [hRRes] at hAff2; dsimp only at hAff2
          rcases hAff2 with ⟨hFreshName, hNameNoRet, hAffBody, hBodyExitWhole⟩
          let lBodyIn := if prog.needsDrop ty then (name, ty) :: lR else lR
          let S_body := bindSlotIfProj (lR.map Prod.fst) S1 name ty rhs
          have hBindEq : bindSlotIfProj (lR.map Prod.fst) S1 name ty rhs' = S_body := by
            have hb := bindSlotIfProj_insertDropsExpr f' prog liveIn uid rhs
              (lR.map Prod.fst) S1 name ty hDepthR (by rw [hRRes])
            rw [hRRes] at hb; exact hb
          have hNdR : (lR.map Prod.fst).Nodup := hNd.sublist hSubR
          have hNoRetR : ∀ n ∈ lR.map Prod.fst, notRetName n := fun n hn => hNoRet n (hSubR.subset hn)
          have hAllNDR : LiveAllNeedsDrop prog lR := fun p hp => hAllND p (hMemR p hp)
          have hAllNDBodyIn : LiveAllNeedsDrop prog lBodyIn := by
            intro p hp
            dsimp only [lBodyIn] at hp
            split at hp
            · rename_i hND
              cases hp with
              | head => exact hND
              | tail _ ht => exact hAllNDR p ht
            · exact hAllNDR p hp
          have hNdBodyIn : (lBodyIn.map Prod.fst).Nodup := by
            dsimp only [lBodyIn]
            split
            · rename_i hND
              exact List.nodup_cons.mpr ⟨(hFreshName (Or.inl hND)).1, hNdR⟩
            · exact hNdR
          have hNoRetBodyIn : ∀ n ∈ lBodyIn.map Prod.fst, notRetName n := by
            intro n hn
            dsimp only [lBodyIn] at hn
            split at hn
            · simp only [List.map_cons, List.mem_cons] at hn
              rcases hn with rfl | hInR
              · exact hNameNoRet
              · exact hNoRetR n hInR
            · exact hNoRetR n hn
          have hMapBodyIn : lBodyIn.map Prod.fst = if prog.needsDrop ty then name :: lR.map Prod.fst else lR.map Prod.fst := by
            dsimp only [lBodyIn]; split <;> simp
          have hNoRetSBody : noRetInState S_body :=
            noRetInState_bindSlotIfProj (lR.map Prod.fst) S1 name ty rhs hNoRetR hNoRetS1
          have hB := ih lBodyIn S_body u1 body S_out hDepthB hNdBodyIn hNoRetBodyIn hAllNDBodyIn hNoRetSBody hAffBody
          have hSubB := insertDropsExpr_liveOut_sublist f' prog lBodyIn u1 body
          cases hBRes : insertDropsExpr f' prog lBodyIn u1 body with
          | mk body' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            rw [hBRes] at hB hSubB; dsimp only at hB hSubB
            cases dB with
            | true =>
              simp only [↓reduceIte] at hB ⊢
              intro H_any S_any
              rcases hB H_any S_any with ⟨S_end, hSub, hCons, hHB_B⟩
              refine ⟨S_end, hSub, hCons, .letVal hR_HB hFreshName ?_⟩
              rw [hBindEq, ← hMapBodyIn]
              exact hHB_B
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
              rcases hB with ⟨hB_HB, hNoRetSout⟩
              refine ⟨?_, hNoRetSout⟩
              refine .letVal hR_HB hFreshName ?_
              rw [hBindEq, ← hMapBodyIn]
              cases hStill : lB.any (fun (n, _) => n == name) with
              | true =>
                simp only [↓reduceIte]
                have hNameInLB : name ∈ lB.map Prod.fst := by
                  rcases List.any_eq_true.mp hStill with ⟨⟨bn, bt⟩, hbIn, hbEq⟩
                  have heq : bn = name := beq_iff_eq.mp hbEq
                  exact List.mem_map.mpr ⟨(bn, bt), hbIn, heq⟩
                have hExitInfo := hBodyExitWhole hDepthB (by rw [hBRes]) (by rw [hBRes]; exact hStill)
                have hDropsSub : ∀ n ∈ ([(name, ty)] : LiveSet).map Prod.fst, n ∈ lB.map Prod.fst := by
                  intro n hn; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hn; subst hn; exact hNameInLB
                have hDropsNd : (([(name, ty)] : LiveSet).map Prod.fst).Nodup := by simp
                have hDropsND : LiveAllNeedsDrop prog [(name, ty)] := by
                  intro p hp; simp at hp; subst hp; exact hExitInfo.1
                have hDropsWhole : noConsumedIn [(name, ty)] S_out := by
                  intro n hn; simp at hn; subst hn; exact hExitInfo.2.1
                have hFreshRet : s!"_ret_{u2}" ∉ lB.map Prod.fst := fun hm =>
                  hNoRetBodyIn _ (hSubB.subset hm) ⟨u2, rfl⟩
                have hAtomDisj : ∀ a, body' = .atom a ->
                    atomNotDeadSlot ((lBodyIn.map Prod.fst).filter (fun n => !([(name, ty)].any (·.1 == n)))) S_body a ∧
                    match a with
                    | .var n t => prog.needsDrop t = true -> n ∉ ([(name, ty)] : LiveSet).map Prod.fst
                    | _ => True := by
                  intro a ha
                  refine ⟨hExitInfo.2.2 a (by rw [hBRes]; exact ha), ?_⟩
                  have hNDAtom := insertDropsExpr_atom_not_in_liveOut f' prog lBodyIn u1 body hDepthB
                    (by rw [hBRes]) a (by rw [hBRes]; exact ha)
                  rw [hBRes] at hNDAtom; dsimp only at hNDAtom
                  cases a with
                  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt =>
                    intro hND hInSingle
                    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hInSingle
                    subst hInSingle
                    exact hNDAtom hND hNameInLB
                have hWrap := heapBalanced_wrapDropsAtExit prog [(name, ty)] body' u2
                  (lBodyIn.map Prod.fst) (lB.map Prod.fst) S_body S_out
                  hNoRetSout hB_HB hDropsSub hDropsNd hDropsND hDropsWhole hFreshRet hAtomDisj
                have hEqOut : (lB.map Prod.fst).filter (fun n => !([(name, ty)].any (·.1 == n))) =
                    (removeLive name lB).map Prod.fst := by
                  rw [map_fst_removeLive]
                  congr 1; funext n
                  simp only [List.any_cons, List.any_nil, Bool.or_false]
                  cases h : (name == n) with
                  | true =>
                    have heq : name = n := beq_iff_eq.mp h; subst heq; simp
                  | false =>
                    have hne : n ≠ name := fun heq => by subst heq; simp at h
                    simp [bne_iff_ne.mpr hne]
                rw [hEqOut] at hWrap
                exact hWrap
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hNameNotLB : name ∉ lB.map Prod.fst := by
                  intro hm
                  rcases List.mem_map.mp hm with ⟨⟨bn, bt⟩, hbIn, heq⟩
                  have : lB.any (fun (n, _) => n == name) = true :=
                    List.any_eq_true.mpr ⟨(bn, bt), hbIn, beq_iff_eq.mpr heq⟩
                  rw [hStill] at this; cases this
                rw [map_fst_removeLive, list_filter_not_mem hNameNotLB]
                exact hB_HB
    | caseBool scrut onT onF resTy =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthT : exprDepth onT ≤ f' := by split at hDepth <;> omega
      have hDepthF : exprDepth onF ≤ f' := by split at hDepth <;> omega
      rcases hAff with ⟨S1, S2, hAffT, hAffF, hJoinT, hJoinF, hNoRetSout, hExtraWhole⟩
      unfold insertDropsExpr; dsimp only
      have hT := ih liveIn S uid onT S1 hDepthT hNd hNoRet hAllND hNoRetS hAffT
      have hSubT := insertDropsExpr_liveOut_sublist f' prog liveIn uid onT
      have hMemT := insertDropsExpr_liveOut_mem f' prog liveIn uid onT
      cases hTRes : insertDropsExpr f' prog liveIn uid onT with
      | mk t' restT =>
        rcases restT with ⟨lT, dT, u1⟩
        rw [hTRes] at hT hSubT hMemT; dsimp only at hT hSubT hMemT
        have hF := ih liveIn S u1 onF S2 hDepthF hNd hNoRet hAllND hNoRetS hAffF
        have hSubF := insertDropsExpr_liveOut_sublist f' prog liveIn u1 onF
        have hMemF := insertDropsExpr_liveOut_mem f' prog liveIn u1 onF
        cases hFRes : insertDropsExpr f' prog liveIn u1 onF with
        | mk f'' restF =>
          rcases restF with ⟨lF, dF, u2⟩
          rw [hFRes] at hF hSubF hMemF; dsimp only at hF hSubF hMemF
          cases dT with
          | true =>
            cases dF with
            | true =>
              simp only [Bool.and_self, ↓reduceIte] at hT hF ⊢
              intro H_any S_any
              let S_mid : SlotState := { slots := S.slots ++ S_any.slots, consumed := S_any.consumed }
              rcases hT H_any S_mid with ⟨S1e, hSub1, hCons1, hHBT⟩
              rcases hF H_any S_mid with ⟨S2e, hSub2, hCons2, hHBF⟩
              exact ⟨S_mid, fun _ h => List.mem_append_right _ h, fun _ h => h,
                     .caseBool hHBT hHBF
                       ⟨fun _ h => List.mem_append_left _ h, hSub1, hCons1⟩
                       ⟨fun _ h => List.mem_append_left _ h, hSub2, hCons2⟩⟩
            | false =>
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
              rcases hF with ⟨hF_HB, _⟩
              rcases hT (lF.map Prod.fst) S_out with ⟨S1e, hSub1, hCons1, hHBT⟩
              exact ⟨.caseBool hHBT hF_HB ⟨hJoinF.1, hSub1, hCons1⟩ hJoinF, hNoRetSout⟩
          | false =>
            cases dF with
            | true =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
              rcases hT with ⟨hT_HB, _⟩
              rcases hF (lT.map Prod.fst) S_out with ⟨S2e, hSub2, hCons2, hHBF⟩
              exact ⟨.caseBool hT_HB hHBF hJoinT ⟨hJoinT.1, hSub2, hCons2⟩, hNoRetSout⟩
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
              rcases hT with ⟨hT_HB, hNoRetS1⟩
              rcases hF with ⟨hF_HB, hNoRetS2⟩
              let commonLive := liveIn.filter fun (n, _) => lT.any (·.1 == n) && lF.any (·.1 == n)
              let extraT := lT.filter fun (n, _) => !(commonLive.any (·.1 == n))
              let extraF := lF.filter fun (n, _) => !(commonLive.any (·.1 == n))
              let u3 := (wrapDropsAtExit extraT t' u2).2
              have hEW := hExtraWhole f' uid hDepthT hDepthF (by rw [hTRes]) (by rw [hTRes]; dsimp only; rw [hFRes])
              rw [hTRes] at hEW; dsimp only at hEW; rw [hFRes] at hEW; dsimp only at hEW
              have hSubC := sublist_map_filter_fst liveIn (fun (n, _) => lT.any (·.1 == n) && lF.any (·.1 == n))
              have hNdT : (lT.map Prod.fst).Nodup := hNd.sublist hSubT
              have hNdF : (lF.map Prod.fst).Nodup := hNd.sublist hSubF
              have hCInT : ∀ n ∈ commonLive.map Prod.fst, n ∈ lT.map Prod.fst := by
                intro n hn
                rcases List.mem_map.mp hn with ⟨⟨cn, ct⟩, hcIn, rfl⟩
                have hBoth := (List.mem_filter.mp hcIn).2
                rcases List.any_eq_true.mp (Bool.and_eq_true_iff.mp hBoth).1 with ⟨⟨tn, tt⟩, htIn, htEq⟩
                exact List.mem_map.mpr ⟨(tn, tt), htIn, beq_iff_eq.mp htEq⟩
              have hCInF : ∀ n ∈ commonLive.map Prod.fst, n ∈ lF.map Prod.fst := by
                intro n hn
                rcases List.mem_map.mp hn with ⟨⟨cn, ct⟩, hcIn, rfl⟩
                have hBoth := (List.mem_filter.mp hcIn).2
                rcases List.any_eq_true.mp (Bool.and_eq_true_iff.mp hBoth).2 with ⟨⟨fn, ft⟩, hfIn, hfEq⟩
                exact List.mem_map.mpr ⟨(fn, ft), hfIn, beq_iff_eq.mp hfEq⟩
              have hExtraTND : LiveAllNeedsDrop prog extraT := fun p hp => hAllND p (hMemT p (List.mem_filter.mp hp).1)
              have hExtraFND : LiveAllNeedsDrop prog extraF := fun p hp => hAllND p (hMemF p (List.mem_filter.mp hp).1)
              have hWrapT := heapBalanced_wrapDropsAtExit prog extraT t' u2
                (liveIn.map Prod.fst) (lT.map Prod.fst) S S1
                hNoRetS1 hT_HB
                (fun n hn => (sublist_map_filter_fst lT _).subset hn)
                (hNdT.sublist (sublist_map_filter_fst lT _))
                hExtraTND hEW.1
                (fun hm => hNoRet _ (hSubT.subset hm) ⟨u2, rfl⟩)
                (fun a ha => by
                  refine ⟨hEW.2.2.1 a ha, ?_⟩
                  have hNA := insertDropsExpr_atom_not_in_liveOut f' prog liveIn uid onT hDepthT
                    (by rw [hTRes]) a (by rw [hTRes]; exact ha)
                  rw [hTRes] at hNA; dsimp only at hNA
                  cases a with
                  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lT _).subset hm))
              rw [filter_extra_eq_common liveIn lT commonLive hNd hSubT hSubC hCInT] at hWrapT
              have hWrapF := heapBalanced_wrapDropsAtExit prog extraF f'' u3
                (liveIn.map Prod.fst) (lF.map Prod.fst) S S2
                hNoRetS2 hF_HB
                (fun n hn => (sublist_map_filter_fst lF _).subset hn)
                (hNdF.sublist (sublist_map_filter_fst lF _))
                hExtraFND hEW.2.1
                (fun hm => hNoRet _ (hSubF.subset hm) ⟨u3, rfl⟩)
                (fun a ha => by
                  refine ⟨hEW.2.2.2 a ha, ?_⟩
                  have hNA := insertDropsExpr_atom_not_in_liveOut f' prog liveIn u1 onF hDepthF
                    (by rw [hFRes]) a (by rw [hFRes]; exact ha)
                  rw [hFRes] at hNA; dsimp only at hNA
                  cases a with
                  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lF _).subset hm))
              rw [filter_extra_eq_common liveIn lF commonLive hNd hSubF hSubC hCInF] at hWrapF
              exact ⟨.caseBool hWrapT hWrapF hJoinT hJoinF, hNoRetSout⟩
    | caseInt scrut brs defBr resTy =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthBrs : exprBranchesDepth brs ≤ f' := by split at hDepth <;> omega
      have hDepthDef : exprDepth defBr ≤ f' := by split at hDepth <;> omega
      rcases hAff with ⟨hAffBrs, hNoRetSout, Sdef, hAffDef, hJoinDef, hDefWhole⟩
      unfold insertDropsExpr; dsimp only
      have hProcInfo : ∀ (bs : List (Int × CoreExpr)) (u : Nat),
          exprBranchesDepth bs ≤ f' ->
          AffineValidBranches prog liveIn S S_out bs ->
          ∀ k e' lBr dBr, (k, e', lBr, dBr) ∈ (insertDropsBranches f' prog liveIn u bs).1 ->
            ((lBr.map Prod.fst).Sublist (liveIn.map Prod.fst)) ∧
            (∀ p ∈ lBr, p ∈ liveIn) ∧
            (if dBr then ∀ (H_any : List String) (S_any : SlotState), ∃ S_end,
                (∀ c ∈ S_any.slots, c ∈ S_end.slots) ∧
                (∀ cp ∈ S_end.consumed, cp ∈ S_any.consumed) ∧
                HeapBalanced prog (liveIn.map Prod.fst) S e' H_any S_end
             else (∃ Sbr, slotStateValidJoin S S_out Sbr ∧ noConsumedIn lBr Sbr ∧ noRetInState Sbr ∧
                    HeapBalanced prog (liveIn.map Prod.fst) S e' (lBr.map Prod.fst) Sbr ∧
                    ∀ a, e' = .atom a -> ∀ extra : LiveSet,
                      (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                      atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a) ∧
                  ∀ a, e' = .atom a -> match a with
                    | .var vn vt => prog.needsDrop vt = true -> vn ∉ lBr.map Prod.fst
                    | _ => True) := by
        intro bs
        induction bs with
        | nil => intro _ _ _ _ _ _ _ h; simp [insertDropsBranches] at h
        | cons kv rest ihb =>
          rcases kv with ⟨kb, br⟩
          intro u hDB hAB k e' lBr dBr hMem
          simp only [exprBranchesDepth, Nat.max_def] at hDB
          have hD1 : exprDepth br ≤ f' := by split at hDB <;> omega
          have hDR : exprBranchesDepth rest ≤ f' := by split at hDB <;> omega
          unfold insertDropsBranches at hMem; dsimp only at hMem
          cases hMem with
          | head =>
            refine ⟨insertDropsExpr_liveOut_sublist f' prog liveIn u br,
                    insertDropsExpr_liveOut_mem f' prog liveIn u br, ?_⟩
            rcases hAB.1 with ⟨Sbr, hAffBr, hJoinBr, hBrWhole⟩
            have hHB := ih liveIn S u br Sbr hD1 hNd hNoRet hAllND hNoRetS hAffBr
            cases hdb : (insertDropsExpr f' prog liveIn u br).2.2.1 with
            | true => simp only [hdb, ↓reduceIte] at hHB ⊢; exact hHB
            | false =>
              simp only [hdb, Bool.false_eq_true, ↓reduceIte] at hHB ⊢
              have hBW := hBrWhole f' u hD1 hdb
              exact ⟨⟨Sbr, hJoinBr, hBW.1, hHB.2, hHB.1, hBW.2⟩,
                     insertDropsExpr_atom_not_in_liveOut f' prog liveIn u br hD1 hdb⟩
          | tail _ ht =>
            exact ihb _ hDR hAB.2 k e' lBr dBr ht
      have hBrsOk := hProcInfo brs uid hDepthBrs hAffBrs
      cases hProcRes : insertDropsBranches f' prog liveIn uid brs with
      | mk proc u1 =>
        rw [hProcRes] at hBrsOk; dsimp only at hBrsOk
        have hDefOk := ih liveIn S u1 defBr Sdef hDepthDef hNd hNoRet hAllND hNoRetS hAffDef
        have hSubDef := insertDropsExpr_liveOut_sublist f' prog liveIn u1 defBr
        have hMemDef := insertDropsExpr_liveOut_mem f' prog liveIn u1 defBr
        cases hDefRes : insertDropsExpr f' prog liveIn u1 defBr with
        | mk def' restDef =>
          rcases restDef with ⟨lDef, dDef, u2⟩
          rw [hDefRes] at hDefOk hSubDef hMemDef; dsimp only at hDefOk hSubDef hMemDef
          cases hNonDiv : (proc.filterMap fun (_, _, l, d) => if d then none else some l) ++
              (if dDef then [] else [lDef]) with
          | nil =>
            have hAllBrsDiv : ∀ k e' lBr dBr, (k, e', lBr, dBr) ∈ proc -> dBr = true := by
              intro k e' lBr dBr hm
              cases hd : dBr with
              | true => rfl
              | false =>
                have hInND : lBr ∈ (proc.filterMap fun (_, _, l, d) => if d then none else some l) ++
                    (if dDef then [] else [lDef]) :=
                  List.mem_append_left _ (List.mem_filterMap.mpr ⟨(k, e', lBr, false), hd ▸ hm, rfl⟩)
                rw [hNonDiv] at hInND; cases hInND
            have hDefDiv : dDef = true := by
              cases hd : dDef with
              | true => rfl
              | false =>
                have hInND : lDef ∈ (proc.filterMap fun (_, _, l, d) => if d then none else some l) ++
                    (if dDef then [] else [lDef]) :=
                  List.mem_append_right _ (by simp [hd])
                rw [hNonDiv] at hInND; cases hInND
            intro H_any S_any
            let S_mid : SlotState := { slots := S.slots ++ S_any.slots, consumed := S_any.consumed }
            letI := Classical.propDecidable
            have hBrEx : ∀ k br', (k, br') ∈ proc.map (fun (k, e', _, _) => (k, e')) ->
                ∃ Sbr, HeapBalanced prog (liveIn.map Prod.fst) S br' H_any Sbr ∧
                  slotStateValidJoin S S_mid Sbr := by
              intro k br' hm
              rcases List.mem_map.mp hm with ⟨⟨k0, e0, l0, d0⟩, hInP, hEq⟩
              injection hEq with hk he; subst hk; subst he
              have hdTrue := hAllBrsDiv k0 e0 l0 d0 hInP
              have hInfo := (hBrsOk k0 e0 l0 d0 hInP).2.2
              simp only [hdTrue, ↓reduceIte] at hInfo
              rcases hInfo H_any S_mid with ⟨Sbr, hSub, hCons, hHB⟩
              exact ⟨Sbr, hHB, fun _ h => List.mem_append_left _ h, hSub, hCons⟩
            let Sbrs : Int × CoreExpr -> SlotState := fun p =>
              if h : ∃ Sbr, HeapBalanced prog (liveIn.map Prod.fst) S p.2 H_any Sbr ∧
                  slotStateValidJoin S S_mid Sbr
              then Classical.choose h else SlotState.empty
            have hSbrsOk : ∀ k br', (k, br') ∈ proc.map (fun (k, e', _, _) => (k, e')) ->
                HeapBalanced prog (liveIn.map Prod.fst) S br' H_any (Sbrs (k, br')) ∧
                slotStateValidJoin S S_mid (Sbrs (k, br')) := by
              intro k br' hm
              have hEx := hBrEx k br' hm
              dsimp only [Sbrs]; rw [dite_eq_left hEx]; exact Classical.choose_spec hEx
            simp only [hDefDiv, ↓reduceIte] at hDefOk
            rcases hDefOk H_any S_mid with ⟨Sde, hSubD, hConsD, hHBD⟩
            exact ⟨S_mid, fun _ h => List.mem_append_right _ h, fun _ h => h,
                   .caseInt Sbrs (fun k b hm => (hSbrsOk k b hm).1) (fun k b hm => (hSbrsOk k b hm).2)
                     hHBD ⟨fun _ h => List.mem_append_left _ h, hSubD, hConsD⟩⟩
          | cons firstL restLs =>
            let allLives := firstL :: restLs
            let commonLive := liveIn.filter fun (n, _) => allLives.all (fun ls => ls.any (·.1 == n))
            have hSubC := sublist_map_filter_fst liveIn (fun (n, _) => allLives.all (fun ls => ls.any (·.1 == n)))
            have hCInAny : ∀ ls ∈ allLives, ∀ n ∈ commonLive.map Prod.fst, n ∈ ls.map Prod.fst := by
              intro ls hls n hn
              rcases List.mem_map.mp hn with ⟨⟨cn, ct⟩, hcIn, rfl⟩
              have hAll := (List.mem_filter.mp hcIn).2
              have hLsTrue := List.all_eq_true.mp hAll ls hls
              rcases List.any_eq_true.mp hLsTrue with ⟨⟨xn, xt⟩, hxIn, hxEq⟩
              exact List.mem_map.mpr ⟨(xn, xt), hxIn, beq_iff_eq.mp hxEq⟩
            have hWrapBrs : ∀ (ps : List (Int × CoreExpr × LiveSet × Bool)) (uw : Nat),
                (∀ k e' lBr dBr, (k, e', lBr, dBr) ∈ ps ->
                  (k, e', lBr, dBr) ∈ proc) ->
                ∀ k brFinal, (k, brFinal) ∈ (wrapCaseIntBranches commonLive uw ps).1 ->
                  ∃ Sbr, HeapBalanced prog (liveIn.map Prod.fst) S brFinal (commonLive.map Prod.fst) Sbr ∧
                    slotStateValidJoin S S_out Sbr := by
              intro ps
              induction ps with
              | nil => intro _ _ _ _ h; simp [wrapCaseIntBranches] at h
              | cons item rest ihw =>
                rcases item with ⟨kb, eb, lb, db⟩
                intro uw hSubPs k brFinal hm
                unfold wrapCaseIntBranches at hm
                have hInProc := hSubPs kb eb lb db (List.Mem.head _)
                have hInfo := hBrsOk kb eb lb db hInProc
                cases db with
                | true =>
                  simp only [↓reduceIte] at hm hInfo
                  cases hm with
                  | head =>
                    rcases hInfo.2.2 (commonLive.map Prod.fst) S_out with ⟨Sbr, hSub, hCons, hHB⟩
                    exact ⟨Sbr, hHB, hJoinDef.1, hSub, hCons⟩
                  | tail _ ht => exact ihw uw (fun _ _ _ _ h => hSubPs _ _ _ _ (List.Mem.tail _ h)) k brFinal ht
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hm hInfo
                  cases hm with
                  | head =>
                    rcases hInfo.2.2.1 with ⟨Sbr, hJoinBr, hWholeBr, hNoRetSbr, hHBbr, hAtomBr⟩
                    have hLbInAll : lb ∈ allLives := by
                      dsimp only [allLives]; rw [← hNonDiv]
                      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨(kb, eb, lb, false), hInProc, rfl⟩)
                    let extra := lb.filter fun (n, _) => !(commonLive.any (·.1 == n))
                    have hNdLb : (lb.map Prod.fst).Nodup := hNd.sublist hInfo.1
                    have hExtraND : LiveAllNeedsDrop prog extra := fun p hp =>
                      hAllND p (hInfo.2.1 p (List.mem_filter.mp hp).1)
                    have hExtraWhole : noConsumedIn extra Sbr := fun n hn =>
                      hWholeBr n ((sublist_map_filter_fst lb _).subset hn)
                    have hW := heapBalanced_wrapDropsAtExit prog extra eb uw
                      (liveIn.map Prod.fst) (lb.map Prod.fst) S Sbr
                      hNoRetSbr hHBbr
                      (fun n hn => (sublist_map_filter_fst lb _).subset hn)
                      (hNdLb.sublist (sublist_map_filter_fst lb _))
                      hExtraND hExtraWhole
                      (fun hm => hNoRet _ (hInfo.1.subset hm) ⟨uw, rfl⟩)
                      (fun a ha => by
                        refine ⟨hAtomBr a ha extra (fun n hn => (sublist_map_filter_fst lb _).subset hn), ?_⟩
                        have hNA := hInfo.2.2.2 a ha
                        cases a with
                        | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
                        | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lb _).subset hm))
                    rw [filter_extra_eq_common liveIn lb commonLive hNd hInfo.1 hSubC (hCInAny lb hLbInAll)] at hW
                    exact ⟨Sbr, hW, hJoinBr⟩
                  | tail _ ht =>
                    exact ihw _ (fun _ _ _ _ h => hSubPs _ _ _ _ (List.Mem.tail _ h)) k brFinal ht
            have hWrapAll := hWrapBrs proc u2 (fun _ _ _ _ h => h)
            letI := Classical.propDecidable
            let Sbrs : Int × CoreExpr -> SlotState := fun p =>
              if h : ∃ Sbr, HeapBalanced prog (liveIn.map Prod.fst) S p.2 (commonLive.map Prod.fst) Sbr ∧
                  slotStateValidJoin S S_out Sbr
              then Classical.choose h
              else SlotState.empty
            have hSbrsOk : ∀ k brFinal, (k, brFinal) ∈ (wrapCaseIntBranches commonLive u2 proc).1 ->
                HeapBalanced prog (liveIn.map Prod.fst) S brFinal (commonLive.map Prod.fst) (Sbrs (k, brFinal)) ∧
                slotStateValidJoin S S_out (Sbrs (k, brFinal)) := by
              intro k brFinal hm
              have hEx := hWrapAll k brFinal hm
              dsimp only [Sbrs]
              rw [dite_eq_left hEx]
              exact Classical.choose_spec hEx
            cases dDef with
            | true =>
              simp only [↓reduceIte] at hDefOk
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hDefOk (commonLive.map Prod.fst) S_out with ⟨Sde, hSubD, hConsD, hHBD⟩
              exact ⟨.caseInt Sbrs (fun k b hm => (hSbrsOk k b hm).1) (fun k b hm => (hSbrsOk k b hm).2)
                hHBD ⟨hJoinDef.1, hSubD, hConsD⟩, hNoRetSout⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hDefOk ⊢
              rcases hDefOk with ⟨hDef_HB, hNoRetSdef⟩
              have hLDefInAll : lDef ∈ allLives := by
                dsimp only [allLives]; rw [← hNonDiv]
                exact List.mem_append_right _ (by simp)
              let extra := lDef.filter fun (n, _) => !(commonLive.any (·.1 == n))
              let u3 := (wrapCaseIntBranches commonLive u2 proc).2
              have hNdDef : (lDef.map Prod.fst).Nodup := hNd.sublist hSubDef
              have hDefW0 := hDefWhole f' u1 hDepthDef (by rw [hDefRes])
              rw [hDefRes] at hDefW0; dsimp only at hDefW0
              have hExtraDefND : LiveAllNeedsDrop prog extra := fun p hp =>
                hAllND p (hMemDef p (List.mem_filter.mp hp).1)
              have hExtraDefWhole : noConsumedIn extra Sdef := fun n hn =>
                hDefW0.1 n ((sublist_map_filter_fst lDef _).subset hn)
              have hW := heapBalanced_wrapDropsAtExit prog extra def' u3
                (liveIn.map Prod.fst) (lDef.map Prod.fst) S Sdef
                hNoRetSdef hDef_HB
                (fun n hn => (sublist_map_filter_fst lDef _).subset hn)
                (hNdDef.sublist (sublist_map_filter_fst lDef _))
                hExtraDefND hExtraDefWhole
                (fun hm => hNoRet _ (hSubDef.subset hm) ⟨u3, rfl⟩)
                (fun a ha => by
                  refine ⟨hDefW0.2 a ha extra (fun n hn => (sublist_map_filter_fst lDef _).subset hn), ?_⟩
                  have hNA := insertDropsExpr_atom_not_in_liveOut f' prog liveIn u1 defBr hDepthDef
                    (by rw [hDefRes]) a (by rw [hDefRes]; exact ha)
                  rw [hDefRes] at hNA; dsimp only at hNA
                  cases a with
                  | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lDef _).subset hm))
              rw [filter_extra_eq_common liveIn lDef commonLive hNd hSubDef hSubC (hCInAny lDef hLDefInAll)] at hW
              exact ⟨.caseInt Sbrs (fun k b hm => (hSbrsOk k b hm).1) (fun k b hm => (hSbrsOk k b hm).2) hW
                hJoinDef, hNoRetSout⟩

/-- **Function-Level Zero-Leak & Zero-Double-Free Soundness (`insertFnDrops_zero_leak_zero_double_free`):**
    For every affine-valid user function `fn` starting from `SlotState.empty` whose exit-live
    parameters carry no partially-consumed child fields (`noConsumedIn rem S_out`),
    `(insertFnDrops prog fn).body` starts with all drop-requiring parameters live and exits EVERY
    normal path with empty heap `[]` and zero live slot capabilities (`∀ c ∈ S_out.slots, slotIsValid [] S_out c = false`) —
    **ZERO MEMORY LEAKS, ZERO DOUBLE-FREES, ZERO ALIAS/CLONE/BORROW/PROJ/PARENT-CHILD UAF,
    ZERO OWNED-OR-BORROW SHADOWING, ZERO OWNER-NAME RESURRECTION, and ZERO BORROW-PARAM DROPS!** -/
theorem insertFnDrops_zero_leak_zero_double_free (prog : CoreProgram) (fn : CoreFn)
    (S_out : SlotState)
    (hUser : fn.isCompilerGenerated = false)
    (hDepth : exprDepth fn.body ≤ 8192)
    (hNd : ((fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ (fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notRetName n)
    (hNoPartial : noConsumedIn (insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)) 0 fn.body).2.1 S_out)
    (hAff : AffineValid prog (fn.params.filter (fun (_, t) => prog.needsDrop t)) SlotState.empty fn.body S_out) :
    ∃ S_end, HeapBalanced prog ((fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst) SlotState.empty
      (insertFnDrops prog fn).body [] S_end ∧
      (∀ c ∈ S_end.slots, slotIsValid [] S_end c = false) ∧
      ((insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)) 0 fn.body).2.2.1 = false ->
        S_end = S_out) := by
  unfold insertFnDrops
  simp only [hUser, Bool.false_eq_true, ↓reduceIte]
  let initLive := fn.params.filter (fun (_, t) => prog.needsDrop t)
  have hAllND : LiveAllNeedsDrop prog initLive := fun p hp => (List.mem_filter.mp hp).2
  have hNoRetEmpty : noRetInState SlotState.empty := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hBody := insertDropsExpr_heap_balanced 8192 prog initLive SlotState.empty 0 fn.body S_out
    hDepth hNd hNoRet hAllND hNoRetEmpty hAff
  have hSub := insertDropsExpr_liveOut_sublist 8192 prog initLive 0 fn.body
  have hMem := insertDropsExpr_liveOut_mem 8192 prog initLive 0 fn.body
  cases hRes : insertDropsExpr 8192 prog initLive 0 fn.body with
  | mk b1 rest =>
    rcases rest with ⟨rem, div, u1⟩
    rw [hRes] at hBody hSub hMem hNoPartial; dsimp only at hBody hSub hMem hNoPartial ⊢
    cases div with
    | true =>
      simp only [↓reduceIte] at hBody ⊢
      rcases hBody [] S_out with ⟨S_end, _, _, hHB⟩
      exact ⟨S_end, hHB, fun c _ => slotIsValid_nil S_end c, fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hBody ⊢
      rcases hBody with ⟨hBody_HB, hNoRetSout⟩
      have hW := heapBalanced_wrapDropsAtExit prog rem b1 u1
        (initLive.map Prod.fst) (rem.map Prod.fst) SlotState.empty S_out
        hNoRetSout hBody_HB
        (fun _ h => h)
        (hNd.sublist hSub)
        (fun p hp => hAllND p (hMem p hp))
        hNoPartial
        (fun hm => hNoRet _ (hSub.subset hm) ⟨u1, rfl⟩)
        (fun a ha => by
          refine ⟨?_, ?_⟩
          · cases a with
            | var _ _ => intro c hc; cases hc
            | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
          · have hNA := insertDropsExpr_atom_not_in_liveOut 8192 prog initLive 0 fn.body hDepth
              (by rw [hRes]) a (by rw [hRes]; exact ha)
            rw [hRes] at hNA; exact hNA)
      have hEmpty : (rem.map Prod.fst).filter (fun n => !(rem.any (·.1 == n))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨xn, xt⟩, hIn, rfl⟩
        have : rem.any (·.1 == xn) = true := List.any_eq_true.mpr ⟨(xn, xt), hIn, beq_self_eq_true _⟩
        simp [this]
      rw [hEmpty] at hW
      exact ⟨S_out, hW, fun c _ => slotIsValid_nil S_out c, fun _ => rfl⟩

/-- **Closure-Level Zero-Leak & Zero-Double-Free Soundness (`insertCloDrops_zero_leak_zero_double_free`):**
    For every affine-valid closure body `clo`, `(insertCloDrops prog clo).body` starts with its
    owned call parameters (`SlotState.empty`) and exits EVERY normal path with empty heap `[]`
    and zero live slot capabilities. -/
theorem insertCloDrops_zero_leak_zero_double_free (prog : CoreProgram) (clo : CoreClosureFn)
    (S_out : SlotState)
    (hDepth : exprDepth clo.body ≤ 8192)
    (hNd : ((clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ (clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notRetName n)
    (hNoPartial : noConsumedIn (insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)) 0 clo.body).2.1 S_out)
    (hAff : AffineValid prog (clo.params.filter (fun (_, t) => prog.needsDrop t)) SlotState.empty clo.body S_out) :
    ∃ S_end, HeapBalanced prog ((clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst) SlotState.empty
      (insertCloDrops prog clo).body [] S_end ∧
      (∀ c ∈ S_end.slots, slotIsValid [] S_end c = false) ∧
      ((insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)) 0 clo.body).2.2.1 = false ->
        S_end = S_out) := by
  unfold insertCloDrops
  dsimp only
  let initLive := clo.params.filter (fun (_, t) => prog.needsDrop t)
  have hAllND : LiveAllNeedsDrop prog initLive := fun p hp => (List.mem_filter.mp hp).2
  have hNoRetEmpty : noRetInState SlotState.empty := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hBody := insertDropsExpr_heap_balanced 8192 prog initLive SlotState.empty 0 clo.body S_out
    hDepth hNd hNoRet hAllND hNoRetEmpty hAff
  have hSub := insertDropsExpr_liveOut_sublist 8192 prog initLive 0 clo.body
  have hMem := insertDropsExpr_liveOut_mem 8192 prog initLive 0 clo.body
  cases hRes : insertDropsExpr 8192 prog initLive 0 clo.body with
  | mk b1 rest =>
    rcases rest with ⟨rem, div, u1⟩
    rw [hRes] at hBody hSub hMem hNoPartial; dsimp only at hBody hSub hMem hNoPartial ⊢
    cases div with
    | true =>
      simp only [↓reduceIte] at hBody ⊢
      rcases hBody [] S_out with ⟨S_end, _, _, hHB⟩
      exact ⟨S_end, hHB, fun c _ => slotIsValid_nil S_end c, fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hBody ⊢
      rcases hBody with ⟨hBody_HB, hNoRetSout⟩
      have hW := heapBalanced_wrapDropsAtExit prog rem b1 u1
        (initLive.map Prod.fst) (rem.map Prod.fst) SlotState.empty S_out
        hNoRetSout hBody_HB
        (fun _ h => h)
        (hNd.sublist hSub)
        (fun p hp => hAllND p (hMem p hp))
        hNoPartial
        (fun hm => hNoRet _ (hSub.subset hm) ⟨u1, rfl⟩)
        (fun a ha => by
          refine ⟨?_, ?_⟩
          · cases a with
            | var _ _ => intro c hc; cases hc
            | intLit _ | byteLit _ | floatLit _ | boolLit _ | charLit _ | unitLit => trivial
          · have hNA := insertDropsExpr_atom_not_in_liveOut 8192 prog initLive 0 clo.body hDepth
              (by rw [hRes]) a (by rw [hRes]; exact ha)
            rw [hRes] at hNA; exact hNA)
      have hEmpty : (rem.map Prod.fst).filter (fun n => !(rem.any (·.1 == n))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨xn, xt⟩, hIn, rfl⟩
        have : rem.any (·.1 == xn) = true := List.any_eq_true.mpr ⟨(xn, xt), hIn, beq_self_eq_true _⟩
        simp [this]
      rw [hEmpty] at hW
      exact ⟨S_out, hW, fun c _ => slotIsValid_nil S_out c, fun _ => rfl⟩

/-! ### 6. Fail-Closed Depth Guard Soundness, Non-Vacuity Witness, & 16 Formal Falsification Theorems -/

mutual
  theorem exprBranchesDepth_eq_coreBranchesDepth :
      ∀ brs : List (Int × CoreExpr), exprBranchesDepth brs = coreBranchesDepth brs
    | [] => rfl
    | (_, br) :: rest => by
      simp [exprBranchesDepth, coreBranchesDepth, exprDepth_eq_coreExprDepth br,
            exprBranchesDepth_eq_coreBranchesDepth rest]

  theorem exprDepth_eq_coreExprDepth :
      ∀ e : CoreExpr, exprDepth e = coreExprDepth e
    | .letVal _ _ rhs body => by
      simp [exprDepth, coreExprDepth, exprDepth_eq_coreExprDepth rhs, exprDepth_eq_coreExprDepth body]
    | .caseBool _ onT onF _ => by
      simp [exprDepth, coreExprDepth, exprDepth_eq_coreExprDepth onT, exprDepth_eq_coreExprDepth onF]
    | .caseInt _ brs defBr _ => by
      simp [exprDepth, coreExprDepth, exprBranchesDepth_eq_coreBranchesDepth brs, exprDepth_eq_coreExprDepth defBr]
    | .atom _ | .stringLit _ | .unary _ _ _ | .binary _ _ _ _ | .callDirect _ _ _
    | .callForeign _ _ _ | .makeClosure _ _ _ | .callClosure _ _ _ | .makeTuple _ _
    | .tupleProj _ _ _ | .makeRecord _ _ _ | .recordProj _ _ _ _ | .recordSetInPlace _ _ _ _ _
    | .makeCtor _ _ _ _ | .ctorTag _ _ | .ctorProj _ _ _ _ _ | .makeArray _ _
    | .arraySet _ _ _ _ | .arraySwap _ _ _ _ | .borrowVal _ _ | .takeOwned _ _
    | .cloneVal _ _ | .dropVal _ _ | .freeShallow _ | .trap _ _ => rfl
end

/-- **Fail-Closed Depth-Guard Soundness (`SEAM-1-5b`):**
    Whenever `insertProgramDropsChecked prog = .ok prog'`, `prog'` is identical to
    `insertProgramDrops prog` AND every user function and every closure in `prog` is
    guaranteed to satisfy `exprDepth body ≤ 8192` — directly discharging the depth
    hypothesis of `insertFnDrops_zero_leak_zero_double_free` and
    `insertCloDrops_zero_leak_zero_double_free`. -/
theorem insertProgramDropsChecked_ok_sound (prog prog' : CoreProgram)
    (hOk : insertProgramDropsChecked prog = .ok prog') :
    prog' = insertProgramDrops prog ∧
    (∀ fn ∈ prog.functions, fn.isCompilerGenerated = false -> exprDepth fn.body ≤ 8192) ∧
    (∀ clo ∈ prog.closures, exprDepth clo.body ≤ 8192) := by
  unfold insertProgramDropsChecked at hOk
  cases hFns : prog.functions.find? (fun fn => !fn.isCompilerGenerated && decide (coreExprDepth fn.body > 8192)) with
  | some fn => simp [hFns] at hOk
  | none =>
    simp only [hFns] at hOk
    cases hClos : prog.closures.find? (fun clo => decide (coreExprDepth clo.body > 8192)) with
    | some clo => simp [hClos] at hOk
    | none =>
      simp only [hClos, Except.ok.injEq] at hOk
      refine ⟨hOk.symm, ?_, ?_⟩
      · intro fn hMem hUser
        have hFalse := List.find?_eq_none.mp hFns fn hMem
        rw [exprDepth_eq_coreExprDepth]
        simp only [hUser, Bool.not_false, Bool.true_and, decide_eq_true_eq, Nat.not_lt] at hFalse
        exact hFalse
      · intro clo hMem
        have hFalse := List.find?_eq_none.mp hClos clo hMem
        rw [exprDepth_eq_coreExprDepth]
        simp only [decide_eq_true_eq, Nat.not_lt] at hFalse
        exact hFalse

/-- **Non-Vacuity Witness (`C2-1-3`, `C2-1-4`, `REG2-1`, `REG2B-1..3`, `REG3B-1..2`):**
    Proves that a realistic `Lower.lean`-style multi-field record destructuring function
    (projecting disjoint sibling fields `.record 0` and `.record 1` into `.borrow .string`,
    `.takeOwned` on field 0, `.dropVal` on field 1, `.freeShallow` on the owned record container)
    satisfies monotonic tree-capability `AffineValid` starting from `SlotState.empty` AND produces
    a zero-leak, zero-double-free, zero-UAF `HeapBalanced` body with zero live slots at exit! -/
theorem affineValid_lowered_destructure_non_vacuity_witness :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string), ("bio", .string)] }
    let body : CoreExpr :=
      .letVal "_rf_0" (.borrow .string) (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_om_1" (.borrow .string) (.recordProj (.var "u_u_0" (.record "User")) "User" 1 (.borrow .string))
          (.letVal "u_n_2" .string (.takeOwned (.var "_rf_0" (.borrow .string)) .string)
            (.letVal "_dp_3" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
              (.letVal "_fs_4" .unit (.freeShallow (.var "u_u_0" (.record "User")))
                (.atom (.var "u_n_2" .string))))))
    let fn : CoreFn :=
      { name := "getName", params := [("u_u_0", .record "User")], retTy := .string
      , body := body, isCompilerGenerated := false }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "Witness", exports := ["getName"]
      , adts := [], records := [recInfo], foreigns := [], functions := [fn], closures := [] }
    let sEnd : SlotState :=
      { slots :=
          [ { slotName := "_om_1", rootOwner := "u_u_0", path := [.record 1], canConsume := true }
          , { slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true } ]
      , consumed := [("u_u_0", [.record 1]), ("u_u_0", [.record 0])] }
    AffineValid prog [("u_u_0", .record "User")] SlotState.empty body sEnd ∧
    HeapBalanced prog ["u_u_0"] SlotState.empty (insertFnDrops prog fn).body [] sEnd ∧
    ∀ c ∈ sEnd.slots, slotIsValid [] sEnd c = false := by
  intro recInfo body fn prog sEnd
  have hAff : AffineValid prog [("u_u_0", .record "User")] SlotState.empty body sEnd := by
    refine ⟨SlotState.empty, ⟨⟨⟨(fun _ h => by cases h), fun _ => List.Mem.head _⟩,
            by simp [resolveSlotTarget, SlotState.empty]⟩, rfl⟩, ?_⟩
    intro f0 u0 hD0; dsimp only; intro _
    have hF0 : ∃ f0', f0 = f0' + 1 := by
      cases f0 with | zero => simp [exprDepth] at hD0 | succ k => exact ⟨k, rfl⟩
    rcases hF0 with ⟨f0', rfl⟩
    have hR0 : insertDropsExpr (f0' + 1) prog [("u_u_0", .record "User")] u0
        (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string)) =
        (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string),
         [("u_u_0", .record "User")], false, u0) := rfl
    simp only [hR0, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
               Bool.false_eq_true, ↓reduceIte, bindSlotIfProj, resolveSlotTarget,
               Ty.isBorrow, SlotState.empty]
    refine ⟨(fun _ => ⟨by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩),
            notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
    · let s1 : SlotState :=
        { slots := [{ slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true }]
        , consumed := [] }
      refine ⟨s1, ⟨⟨⟨by intro c hc heq; simp at hc; subst hc; simp at heq,
                     fun _ => List.Mem.head _⟩,
                   by simp [resolveSlotTarget]⟩, rfl⟩, ?_⟩
      intro f1 u1 hD1; dsimp only; intro _
      have hF1 : ∃ f1', f1 = f1' + 1 := by
        cases f1 with | zero => simp [exprDepth] at hD1 | succ k => exact ⟨k, rfl⟩
      rcases hF1 with ⟨f1', rfl⟩
      have hR1 : insertDropsExpr (f1' + 1) prog [("u_u_0", .record "User")] u1
          (.recordProj (.var "u_u_0" (.record "User")) "User" 1 (.borrow .string)) =
          (.recordProj (.var "u_u_0" (.record "User")) "User" 1 (.borrow .string),
           [("u_u_0", .record "User")], false, u1) := rfl
      simp only [hR1, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                 Bool.false_eq_true, ↓reduceIte, bindSlotIfProj, resolveSlotTarget,
                 Ty.isBorrow]
      refine ⟨(fun _ => ⟨by simp, by intro c hc; simp [s1] at hc; subst hc; decide, fun _ h => by cases h⟩),
              notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
      · let s2 : SlotState :=
          { slots :=
              [ { slotName := "_om_1", rootOwner := "u_u_0", path := [.record 1], canConsume := true }
              , { slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true } ]
          , consumed := [("u_u_0", [.record 0])] }
        refine ⟨s2, Or.inr ⟨rfl, by simp,
          ⟨{ slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true },
           by simp [s1], rfl, rfl, by decide, by simp [consumeAtomUncond, removeLive], rfl⟩⟩, ?_⟩
        intro f2 u2 hD2; dsimp only; intro _
        have hF2 : ∃ f2', f2 = f2' + 1 := by
          cases f2 with | zero => simp [exprDepth] at hD2 | succ k => exact ⟨k, rfl⟩
        rcases hF2 with ⟨f2', rfl⟩
        have hR2 : insertDropsExpr (f2' + 1) prog [("u_u_0", .record "User")] u2
            (.takeOwned (.var "_rf_0" (.borrow .string)) .string) =
            (.takeOwned (.var "_rf_0" (.borrow .string)) .string,
             [("u_u_0", .record "User")], false, u2) := rfl
        simp only [hR2, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte,
                   bindSlotIfProj, Ty.isBorrow]
        refine ⟨(fun _ => ⟨by simp, by intro c hc; simp [s2] at hc; rcases hc with rfl | rfl <;> decide,
                           by intro cp hcp; simp [s2] at hcp; subst hcp; decide⟩),
                notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
        · refine ⟨sEnd, Or.inr ⟨rfl, by simp,
            ⟨{ slotName := "_om_1", rootOwner := "u_u_0", path := [.record 1], canConsume := true },
             by simp [s2], rfl, rfl, by decide, by simp [consumeAtomUncond, removeLive], rfl⟩⟩, ?_⟩
          intro f3 u3 hD3; dsimp only; intro _
          have hF3 : ∃ f3', f3 = f3' + 1 := by
            cases f3 with | zero => simp [exprDepth] at hD3 | succ k => exact ⟨k, rfl⟩
          rcases hF3 with ⟨f3', rfl⟩
          have hR3 : insertDropsExpr (f3' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u3
              (.dropVal (.var "_om_1" (.borrow .string)) .string) =
              (.dropVal (.var "_om_1" (.borrow .string)) .string,
               [("u_n_2", .string), ("u_u_0", .record "User")], false, u3) := rfl
          simp only [hR3, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                     Bool.false_eq_true, ↓reduceIte, bindSlotIfProj, Ty.isBorrow]
          refine ⟨(fun h => by rcases h with h | h <;> cases h),
                  notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
          · refine ⟨sEnd, ⟨⟨by simp, by simp [consumeAtomUncond, removeLive]⟩, rfl⟩, ?_⟩
            intro f4 u4 hD4; dsimp only; intro _
            have hF4 : ∃ f4', f4 = f4' + 1 := by
              cases f4 with | zero => simp [exprDepth] at hD4 | succ k => exact ⟨k, rfl⟩
            rcases hF4 with ⟨f4', rfl⟩
            have hR4 : insertDropsExpr (f4' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u4
                (.freeShallow (.var "u_u_0" (.record "User"))) =
                (.freeShallow (.var "u_u_0" (.record "User")),
                 [("u_n_2", .string)], false, u4) := rfl
            simp only [hR4, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                       Bool.false_eq_true, ↓reduceIte, bindSlotIfProj, Ty.isBorrow]
            refine ⟨(fun h => by rcases h with h | h <;> cases h),
                    notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
            · refine ⟨⟨by intro c hc heq; simp [sEnd] at hc; rcases hc with rfl | rfl <;> simp at heq,
                       by simp [consumeAtom, removeLive, CoreProgram.needsDrop, tyNeedsDrop,
                                tyNeedsDrop.go, noConsumedFields, sEnd]⟩,
                      rfl, by intro _; rfl⟩
            · intro _ _ hAny
              rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
              have hpIn := insertDropsExpr_liveOut_mem (f4' + 1) prog [("u_n_2", .string)] u4 _ p hp
              simp at hpIn; subst hpIn; simp at hpEq
          · intro _ _ hAny
            rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
            have hpIn := insertDropsExpr_liveOut_mem (f3' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u3 _ p hp
            simp at hpIn; rcases hpIn with rfl | rfl <;> simp at hpEq
        · intro _ _ _
          refine ⟨trivial, by intro p hp; simp [sEnd] at hp, ?_⟩
          intro a ha
          have hAtom : insertDropsExpr (f2' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u2
              (.letVal "_dp_3" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
                (.letVal "_fs_4" .unit (.freeShallow (.var "u_u_0" (.record "User")))
                  (.atom (.var "u_n_2" .string)))) =
              (.letVal "_dp_3" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
                (.letVal "_fs_4" .unit (.freeShallow (.var "u_u_0" (.record "User")))
                  (.atom (.var "u_n_2" .string))), [], false, u2) := by
            cases f2' with
            | zero => simp [exprDepth] at *
            | succ k =>
              cases k with
              | zero => simp [exprDepth] at *
              | succ k' => rfl
          rw [hAtom] at ha; cases ha
      · intro _ _ hAny
        rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
        have hpIn := insertDropsExpr_liveOut_mem (f1' + 1) prog [("u_u_0", .record "User")] u1 _ p hp
        simp at hpIn; subst hpIn; simp at hpEq
    · intro _ _ hAny
      rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
      have hpIn := insertDropsExpr_liveOut_mem (f0' + 1) prog [("u_u_0", .record "User")] u0 _ p hp
      simp at hpIn; subst hpIn; simp at hpEq
  have hMain := insertFnDrops_zero_leak_zero_double_free prog fn sEnd rfl (by decide) (by decide)
    (by
      intro n hn
      simp [prog, fn, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go] at hn
      rcases hn with ⟨_, ⟨rfl, _⟩, _⟩
      exact notRetName_of_ne_ret_prefix (by decide))
    (by
      have hRemNil : (insertDropsExpr 8192 prog
          (fn.params.filter (fun (_, t) => prog.needsDrop t)) 0 fn.body).2.1 = [] := by decide
      intro n hn; rw [hRemNil] at hn; cases hn)
    hAff
  rcases hMain with ⟨S_end, hHB, hDead, hEq⟩
  have hDivFalse : (insertDropsExpr 8192 prog
      (fn.params.filter (fun (_, t) => prog.needsDrop t)) 0 fn.body).2.2.1 = false := by decide
  have hS : S_end = sEnd := hEq hDivFalse
  subst hS
  exact ⟨hAff, hHB, hDead⟩

/-- **Falsification Theorem 1 (`REG2-1`):** `HeapBalanced` mathematically REFUTES double-dropping
    a projected `.borrow` field slot (`_om_1` dropped twice). -/
theorem heapBalanced_rejects_double_drop_borrow_slot :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadDoubleDrop", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_dp_1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.letVal "_dp_2" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
            (.freeShallow (.var "u_u_0" (.record "User")))))
    ¬ ∃ S_out, HeapBalanced prog ["u_u_0"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ hRest1 =>
    cases hP
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hRest1
    cases hRest1 with
    | letVal hD1 _ hRest2 =>
      cases hD1 with
      | dropVal hC1 =>
        rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hRest2
          cases hRest2 with
          | letVal hD2 _ _ =>
            cases hD2 with
            | dropVal hC2 =>
              rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _⟩⟩
              · cases hNB
              · simp at hIn2; subst hIn2; exact absurd hVal2 (by decide)

/-- **Falsification Theorem 2 (`REG2-1`):** `HeapBalanced` mathematically REFUTES dropping
    a caller-owned `&String` borrow parameter (`SlotState.empty` at function entry). -/
theorem heapBalanced_rejects_drop_borrow_param :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadBorrowDrop", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    ¬ ∃ S_out, HeapBalanced prog [] SlotState.empty (.dropVal (.var "r" (.borrow .string)) .string) [] S_out := by
  intro prog ⟨S_out, hHB⟩
  cases hHB with
  | dropVal hC =>
    rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hIn, _, _, _, _, _⟩⟩
    · cases hNB
    · cases hIn

/-- **Falsification Theorem 3 (`REG2-1`):** `HeapBalanced` mathematically REFUTES use-after-free
    dropping a projected `.borrow` field slot AFTER `.freeShallow` of its owning container. -/
theorem heapBalanced_rejects_drop_slot_after_freeShallow :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadUafDrop", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_fs_1" .unit (.freeShallow (.var "u_u_0" (.record "User")))
          (.dropVal (.var "_om_1" (.borrow .string)) .string))
    ¬ ∃ S_out, HeapBalanced prog ["u_u_0"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ hRest1 =>
    cases hP
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hRest1
    cases hRest1 with
    | letVal hFS _ hRest2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hRest2
        cases hRest2 with
        | dropVal hD =>
          rcases hD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hIn, _, _, hVal, _, _⟩⟩
          · cases hNB
          · simp at hIn; subst hIn; exact absurd hVal (by decide)

/-- **Falsification Theorem 4 (`REG2B-1`):** `HeapBalanced` mathematically REFUTES shadowing a
    live owned handle `"x" ∈ H` with a `.borrow` field projection and double-dropping `"x"`. -/
theorem heapBalanced_rejects_shadow_owned_handle_with_borrow_proj :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadShadow", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "x" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "x" (.borrow .string)) .string)
          (.letVal "_d2" .unit (.dropVal (.var "x" (.borrow .string)) .string)
            (.freeShallow (.var "u" (.record "User")))))
    ¬ ∃ S_out, HeapBalanced prog ["x", "u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP hFresh _ =>
    cases hP
    exact (hFresh (Or.inr rfl)).1 (List.Mem.head _)

/-- **Falsification Theorem 5 (`REG2B-2`):** `HeapBalanced` mathematically REFUTES aliased
    double-free via two `.borrow` projections (`_om_1`, `_om_2`) of the exact same record field. -/
theorem heapBalanced_rejects_alias_double_drop_same_field :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadAlias", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_om_2" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
          (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
            (.letVal "_d2" .unit (.dropVal (.var "_om_2" (.borrow .string)) .string)
              (.freeShallow (.var "u" (.record "User"))))))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ hR2 =>
      cases hP2
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp at hEq1
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR3
              cases hR3 with
              | letVal hD2 _ _ =>
                cases hD2 with
                | dropVal hC2 =>
                  rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _⟩⟩
                  · cases hNB
                  · simp at hIn2
                    rcases hIn2 with rfl | rfl <;> exact absurd hVal2 (by decide)

/-- **Falsification Theorem 6 (`REG2B-2`):** `HeapBalanced` mathematically REFUTES re-projecting
    an already-dropped field (`_om_2 = u.name` AFTER `dropVal _om_1`) and dropping it a second time. -/
theorem heapBalanced_rejects_reproject_after_drop :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadReproj", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.letVal "_om_2" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
            (.letVal "_d2" .unit (.dropVal (.var "_om_2" (.borrow .string)) .string)
              (.freeShallow (.var "u" (.record "User"))))))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD1 _ hR2 =>
      cases hD1 with
      | dropVal hC1 =>
        rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR2
          cases hR2 with
          | letVal hP2 _ _ =>
            cases hP2 with
            | recordProj hPF =>
              have hNoOv := hPF.2
              simp [resolveSlotTarget] at hNoOv
              exact absurd hNoOv (by decide)

/-- **Falsification Theorem 7 (`REG2B-3`):** `HeapBalanced` mathematically REFUTES UAF /
    double-free of a nested child slot (`_p2 = _p1.name`) AFTER dropping its parent slot (`_p1 = o.inner`). -/
theorem heapBalanced_rejects_child_drop_after_parent_drop :
    let outerRec : MonoRecord :=
      { monoName := "Outer", baseName := "Outer", fields := [("inner", .record "Inner")] }
    let innerRec : MonoRecord :=
      { monoName := "Inner", baseName := "Inner", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadChildAfterParent", exports := []
      , adts := [], records := [outerRec, innerRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_p1" (.borrow (.record "Inner")) (.recordProj (.var "o" (.record "Outer")) "Outer" 0 (.borrow (.record "Inner")))
        (.letVal "_p2" (.borrow .string) (.recordProj (.var "_p1" (.borrow (.record "Inner"))) "Inner" 0 (.borrow .string))
          (.letVal "_d1" .unit (.dropVal (.var "_p1" (.borrow (.record "Inner"))) (.record "Inner"))
            (.letVal "_d2" .unit (.dropVal (.var "_p2" (.borrow .string)) .string)
              (.freeShallow (.var "o" (.record "Outer"))))))
    ¬ ∃ S_out, HeapBalanced prog ["o"] SlotState.empty badBody [] S_out := by
  intro outerRec innerRec prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ hR2 =>
      cases hP2
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp at hEq1
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR3
              cases hR3 with
              | letVal hD2 _ _ =>
                cases hD2 with
                | dropVal hC2 =>
                  rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _⟩⟩
                  · cases hNB
                  · simp at hIn2
                    rcases hIn2 with rfl | rfl <;> exact absurd hVal2 (by decide)

/-- **Falsification Theorem 8 (`REG2B-3` dual):** `HeapBalanced` mathematically REFUTES dropping
    a nested parent slot (`_p1 = o.inner`) AFTER its child slot (`_p2 = _p1.name`) was dropped. -/
theorem heapBalanced_rejects_parent_drop_after_child_drop :
    let outerRec : MonoRecord :=
      { monoName := "Outer", baseName := "Outer", fields := [("inner", .record "Inner")] }
    let innerRec : MonoRecord :=
      { monoName := "Inner", baseName := "Inner", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadParentAfterChild", exports := []
      , adts := [], records := [outerRec, innerRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_p1" (.borrow (.record "Inner")) (.recordProj (.var "o" (.record "Outer")) "Outer" 0 (.borrow (.record "Inner")))
        (.letVal "_p2" (.borrow .string) (.recordProj (.var "_p1" (.borrow (.record "Inner"))) "Inner" 0 (.borrow .string))
          (.letVal "_d1" .unit (.dropVal (.var "_p2" (.borrow .string)) .string)
            (.letVal "_d2" .unit (.dropVal (.var "_p1" (.borrow (.record "Inner"))) (.record "Inner"))
              (.freeShallow (.var "o" (.record "Outer"))))))
    ¬ ∃ S_out, HeapBalanced prog ["o"] SlotState.empty badBody [] S_out := by
  intro outerRec innerRec prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ hR2 =>
      cases hP2
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR3
              cases hR3 with
              | letVal hD2 _ _ =>
                cases hD2 with
                | dropVal hC2 =>
                  rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _⟩⟩
                  · cases hNB
                  · simp at hIn2
                    rcases hIn2 with rfl | rfl <;> exact absurd hVal2 (by decide)
            · simp at hEq1

/-- **Falsification Theorem 9 (`REG2B-3` root-owner dual):** `HeapBalanced` mathematically REFUTES
    deep-dropping an owned container `u` AFTER one of its projected fields (`_om_1 = u.name`) was
    already dropped (only `.freeShallow u` is sound after field-level drops!). -/
theorem heapBalanced_rejects_deep_drop_owner_after_field_drop :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadDeepDropOwner", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.dropVal (.var "u" (.record "User")) (.record "User")))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD1 _ hR2 =>
      cases hD1 with
      | dropVal hC1 =>
        rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR2
          cases hR2 with
          | dropVal hD2 =>
            rcases hD2 with ⟨_, _, hWhole, _, _⟩ | ⟨hB, _, _⟩
            · exact hWhole [.record 0] (List.Mem.head _)
            · cases hB

/-- **Falsification Theorem 10 (`REG3B-1`):** `HeapBalanced` mathematically REFUTES shadowing a
    live `.borrow` slot `"s"` with `.borrowVal (.var "other" .string)` and double-freeing `"other"`. -/
theorem heapBalanced_rejects_shadow_borrow_slot_with_borrowVal :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadShadowSlotBV", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "s" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "s" (.borrow .string) (.borrowVal (.var "other" .string) (.borrow .string))
          (.letVal "_d1" .unit (.dropVal (.var "s" (.borrow .string)) .string)
            (.letVal "_d2" .unit (.dropVal (.var "other" .string) .string)
              (.freeShallow (.var "u" (.record "User"))))))
    ¬ ∃ S_out, HeapBalanced prog ["u", "other"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hBV hFresh2 _ =>
      cases hBV
      exact ((hFresh2 (Or.inr rfl)).2.1 _ (List.Mem.head _)).1 rfl

/-- **Falsification Theorem 11 (`REG3B-1`):** `HeapBalanced` mathematically REFUTES shadowing a
    live `.borrow` slot `"s"` with another projection `.recordProj other 0`. -/
theorem heapBalanced_rejects_shadow_borrow_slot_with_proj :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadShadowSlotProj", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "s" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "s" (.borrow .string) (.recordProj (.var "other" (.record "User")) "User" 0 (.borrow .string))
          (.letVal "_d1" .unit (.dropVal (.var "s" (.borrow .string)) .string)
            (.freeShallow (.var "u" (.record "User")))))
    ¬ ∃ S_out, HeapBalanced prog ["u", "other"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 hFresh2 _ =>
      cases hP2
      exact ((hFresh2 (Or.inr rfl)).2.1 _ (List.Mem.head _)).1 rfl

/-- **Falsification Theorem 12 (`REG3B-2`):** `HeapBalanced` mathematically REFUTES UAF cloning
    a `.borrow` slot (`cloneVal _om_1`) AFTER it was dropped (`dropVal _om_1`). -/
theorem heapBalanced_rejects_clone_after_field_drop :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCloneAfterDrop", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.letVal "c" .string (.cloneVal (.var "_om_1" (.borrow .string)) .string)
            (.freeShallow (.var "u" (.record "User")))))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ hR1 =>
    cases hP
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR2
          cases hR2 with
          | letVal hCl _ _ =>
            cases hCl with
            | cloneVal hW =>
              exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 13 (`REG3B-2`):** `HeapBalanced` mathematically REFUTES UAF cloning
    a parent `.borrow` slot (`cloneVal _p1`) AFTER its child slot (`_p2 = _p1.name`) was dropped. -/
theorem heapBalanced_rejects_clone_parent_after_child_drop :
    let outerRec : MonoRecord :=
      { monoName := "Outer", baseName := "Outer", fields := [("inner", .record "Inner")] }
    let innerRec : MonoRecord :=
      { monoName := "Inner", baseName := "Inner", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCloneParent", exports := []
      , adts := [], records := [outerRec, innerRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_p1" (.borrow (.record "Inner")) (.recordProj (.var "o" (.record "Outer")) "Outer" 0 (.borrow (.record "Inner")))
        (.letVal "_p2" (.borrow .string) (.recordProj (.var "_p1" (.borrow (.record "Inner"))) "Inner" 0 (.borrow .string))
          (.letVal "_d1" .unit (.dropVal (.var "_p2" (.borrow .string)) .string)
            (.letVal "c" (.record "Inner") (.cloneVal (.var "_p1" (.borrow (.record "Inner"))) (.record "Inner"))
              (.freeShallow (.var "o" (.record "Outer"))))))
    ¬ ∃ S_out, HeapBalanced prog ["o"] SlotState.empty badBody [] S_out := by
  intro outerRec innerRec prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ hR1 =>
    cases hP1
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ hR2 =>
      cases hP2
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR3
              cases hR3 with
              | letVal hCl _ _ =>
                cases hCl with
                | cloneVal hW =>
                  exact absurd (hW.1 _ (List.Mem.tail _ (List.Mem.head _)) rfl) (by decide)
            · simp at hEq1

/-- **Falsification Theorem 14 (`REG3B-2`):** `HeapBalanced` mathematically REFUTES UAF cloning
    a `.borrow` slot (`cloneVal _om_1`) AFTER `.freeShallow` of its owning container `u`. -/
theorem heapBalanced_rejects_clone_slot_after_freeShallow :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCloneAfterFS", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_fs_1" .unit (.freeShallow (.var "u" (.record "User")))
          (.cloneVal (.var "_om_1" (.borrow .string)) .string))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ hR1 =>
    cases hP
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hFS _ hR2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR2
        cases hR2 with
        | cloneVal hW =>
          exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 15 (`REG3B-2`):** `HeapBalanced` mathematically REFUTES reading an
    already-consumed field via a non-borrow `.recordProj` (`recordProj u "User" 0 .string` after `dropVal _om_1`). -/
theorem heapBalanced_rejects_nonborrow_proj_consumed_field :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadNonBorrowProj", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.letVal "x" .string (.recordProj (.var "u" (.record "User")) "User" 0 .string)
            (.freeShallow (.var "u" (.record "User")))))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ hR1 =>
    cases hP
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR2
          cases hR2 with
          | letVal hP2 _ _ =>
            cases hP2 with
            | recordProj hPF =>
              have hNoOv := hPF.2
              simp [resolveSlotTarget] at hNoOv
              exact absurd hNoOv (by decide)

/-- **Falsification Theorem 16 (`REG3B-1` owner-name resurrection):** `HeapBalanced` mathematically
    REFUTES resurrecting a dead `.borrow` slot `"_s"` by allocating a new owned variable with the
    same name `"u"` after `.freeShallow u`. -/
theorem heapBalanced_rejects_owner_name_resurrection :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadResurrect", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_s" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
          (.letVal "u" (.record "User") (.makeRecord "User" [] (.record "User"))
            (.cloneVal (.var "_s" (.borrow .string)) .string)))
    ¬ ∃ S_out, HeapBalanced prog ["u"] SlotState.empty badBody [] S_out := by
  intro recInfo prog badBody ⟨S_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ hR1 =>
    cases hP
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotIfProj, resolveSlotTarget, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hFS _ hR2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotIfProj, Ty.isBorrow] at hR2
        cases hR2 with
        | letVal hMk hFreshU _ =>
          cases hMk
          exact ((hFreshU (Or.inl rfl)).2.1 _ (List.Mem.head _)).2 rfl

end Xylem.Core
