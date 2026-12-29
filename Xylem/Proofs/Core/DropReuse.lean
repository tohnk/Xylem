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

/-- All Stage 2–7 fixed-width scalars, SIMD vectors, non-owning slices (`Slice`/`StrSlice`),
    copyable generational/arena handles, and linear concurrency capabilities NEVER receive
    implicit drop calls. -/
theorem tyNeedsDrop_stage2_7_non_dropping_false (adts : List MonoAdt) (t : Ty)
    (h : t = .int32 ∨ t = .uint32 ∨ t = .uint64 ∨ t = .float32 ∨
         t = .vec2 ∨ t = .vec3 ∨ t = .vec4 ∨ t = .strSlice ∨ t = .scope ∨
         (∃ e, t = .slice e ∨ t = .arenaId e ∨ t = .slotId e ∨ t = .compactSlotId e ∨
               t = .gcId e ∨ t = .sender e ∨ t = .receiver e ∨ t = .reply e ∨ t = .awaiter e) ∨
         (∃ q r, t = .reqSender q r ∨ t = .reqReceiver q r)) :
    tyNeedsDrop adts t = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨e, hE⟩ | ⟨q, r, hQR⟩
  all_goals try rfl
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hQR with rfl | rfl <;> rfl

/-- All heap-owning container, closure, tuple, and record types ALWAYS require deterministic drop. -/
theorem tyNeedsDrop_owning_containers_true (adts : List MonoAdt) (t : Ty)
    (h : t = .string ∨ (∃ e, t = .array e ∨ t = .box e ∨ t = .arena e ∨ t = .slotMap e ∨
                              t = .compactSlotMap e ∨ t = .gcArena e) ∨
         (∃ k v, t = .secondaryMap k v) ∨ (∃ es, t = .tuple es) ∨
         (∃ n, t = .record n) ∨ (∃ ps r, t = .fn ps r)) :
    tyNeedsDrop adts t = true := by
  rcases h with rfl | ⟨e, hE⟩ | ⟨k, v, rfl⟩ | ⟨es, rfl⟩ | ⟨n, rfl⟩ | ⟨ps, r, rfl⟩
  all_goals try rfl
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem tyNeedsDrop_fieldless_enum_false (adts : List MonoAdt) (mn : String) (madt : MonoAdt)
    (hFind : adts.find? (fun a => a.monoName == mn) = some madt)
    (hRepr : madt.repr = .fieldlessEnum) :
    tyNeedsDrop adts (.adt mn) = false := by
  unfold tyNeedsDrop tyNeedsDrop.go
  simp [hFind, hRepr]

theorem tyNeedsDrop_unboxed_tagged_true (adts : List MonoAdt) (mn : String) (madt : MonoAdt)
    (hFind : adts.find? (fun a => a.monoName == mn) = some madt)
    (hRepr : madt.repr = .unboxedTagged) :
    tyNeedsDrop adts (.adt mn) = true := by
  unfold tyNeedsDrop tyNeedsDrop.go
  simp [hFind, hRepr]

theorem tyNeedsDrop_unknown_adt_fail_closed (adts : List MonoAdt) (mn : String)
    (hNone : adts.find? (fun a => a.monoName == mn) = none) :
    tyNeedsDrop adts (.adt mn) = true := by
  unfold tyNeedsDrop tyNeedsDrop.go
  simp [hNone]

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
      | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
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
    | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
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
    rcases hSim 8192 (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse with ⟨b', hB⟩
    generalize hDrop : insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body = dRes at hB ⊢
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
  rcases hSim 8192 (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse with ⟨b', hB⟩
  generalize hDrop : insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 clo.body = dRes at hB ⊢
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

private theorem evalGcBfs_sim (prog prog2 : CoreProgram) (b' : Nat)
    (hClo : ∀ cloVal cArgs res, res ≠ .outOfSteps ->
      evalCloStep prog (evalExpr b' prog) cloVal cArgs = res ->
      ∃ bOut, evalCloStep prog2 (evalExpr bOut prog2) cloVal cArgs = res)
    (oldUid : Int) (elems : List Val) (chFn : Val)
    (fuel : Nat) (fwd : List (Nat × Nat)) (ord q : List Nat)
    {res : Except EvalResult (List (Nat × Nat) × List Nat)}
    (hNe : res ≠ .error .outOfSteps)
    (h : evalGcBfs prog (evalExpr b' prog) oldUid elems chFn fuel fwd ord q = res) :
    ∃ bOut, evalGcBfs prog2 (evalExpr bOut prog2) oldUid elems chFn fuel fwd ord q = res := by
  induction fuel generalizing fwd ord q with
  | zero =>
    simp [evalGcBfs] at h
    exact absurd h.symm hNe
  | succ f' ih =>
    cases q with
    | nil => exact ⟨0, h⟩
    | cons cur rest =>
      simp only [evalGcBfs] at h ⊢
      cases he : elems[cur]? with
      | none => simp [he] at h; exact ⟨0, by simp [h]⟩
      | some curVal =>
        simp only [he] at h
        cases hstep : evalCloStep prog (evalExpr b' prog) chFn [curVal] with
        | outOfSteps =>
          simp [hstep] at h
          exact absurd h.symm hNe
        | trap r =>
          simp only [hstep] at h; subst h
          rcases hClo chFn [curVal] (.trap r) (by simp) hstep with ⟨b1, hb1⟩
          exact ⟨b1, by simp [hb1]⟩
        | internalError m =>
          simp only [hstep] at h; subst h
          rcases hClo chFn [curVal] (.internalError m) (by simp) hstep with ⟨b1, hb1⟩
          exact ⟨b1, by simp [hb1]⟩
        | ok v =>
          simp only [hstep] at h
          rcases hClo chFn [curVal] (.ok v) (by simp) hstep with ⟨b1, hb1⟩
          cases v with
          | array childVals =>
            simp only at h
            cases hfold : childVals.foldlM (fun x c => evalGcAddNode oldUid elems.length x.1 x.2.1 x.2.2 c) (fwd, ord, rest) with
            | error er =>
              simp only [hfold] at h; subst h
              exact ⟨b1, by simp [hb1, hfold]⟩
            | ok st1 =>
              rcases st1 with ⟨fwd1, ord1, q1⟩
              simp only [hfold] at h
              rcases ih fwd1 ord1 q1 h with ⟨b2, hb2⟩
              have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2)
                (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr1 hv1)
                (by simp) hb1
              have hb2' := evalGcBfs_mono (step2 := evalExpr (max b1 b2) prog2)
                (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr1 hv1)
                oldUid elems chFn f' fwd1 ord1 q1 hNe hb2
              exact ⟨max b1 b2, by dsimp only; rw [hb1']; dsimp only; rw [hfold]; exact hb2'⟩
          | _ =>
            exact ⟨b1, by dsimp only; rw [hb1]; exact h⟩

private theorem evalGcBuildNew_sim (prog prog2 : CoreProgram) (b' : Nat)
    (hClo : ∀ cloVal cArgs res, res ≠ .outOfSteps ->
      evalCloStep prog (evalExpr b' prog) cloVal cArgs = res ->
      ∃ bOut, evalCloStep prog2 (evalExpr bOut prog2) cloVal cArgs = res)
    (elems : List Val) (rmFn remapIdClo : Val) (rem : List Nat) (acc : List Val)
    {res : Except EvalResult (List Val)}
    (hNe : res ≠ .error .outOfSteps)
    (h : evalGcBuildNew prog (evalExpr b' prog) elems rmFn remapIdClo rem acc = res) :
    ∃ bOut, evalGcBuildNew prog2 (evalExpr bOut prog2) elems rmFn remapIdClo rem acc = res := by
  induction rem generalizing acc with
  | nil => exact ⟨0, h⟩
  | cons oldIdx rest ih =>
    simp only [evalGcBuildNew] at h ⊢
    cases he : elems[oldIdx]? with
    | none => simp [he] at h; exact ⟨0, by simp [h]⟩
    | some oldVal =>
      simp only [he] at h
      cases hstep : evalCloStep prog (evalExpr b' prog) rmFn [oldVal, remapIdClo] with
      | outOfSteps =>
        simp [hstep] at h
        exact absurd h.symm hNe
      | trap r =>
        simp only [hstep] at h; subst h
        rcases hClo rmFn [oldVal, remapIdClo] (.trap r) (by simp) hstep with ⟨b1, hb1⟩
        exact ⟨b1, by simp [hb1]⟩
      | internalError m =>
        simp only [hstep] at h; subst h
        rcases hClo rmFn [oldVal, remapIdClo] (.internalError m) (by simp) hstep with ⟨b1, hb1⟩
        exact ⟨b1, by simp [hb1]⟩
      | ok nv =>
        simp only [hstep] at h
        rcases hClo rmFn [oldVal, remapIdClo] (.ok nv) (by simp) hstep with ⟨b1, hb1⟩
        rcases ih (nv :: acc) h with ⟨b2, hb2⟩
        have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2)
          (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr1 hv1)
          (by simp) hb1
        have hb2' := evalGcBuildNew_mono (step2 := evalExpr (max b1 b2) prog2)
          (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr1 hv1)
          elems rmFn remapIdClo rest (nv :: acc) hNe hb2
        exact ⟨max b1 b2, by dsimp only; rw [hb1']; exact hb2'⟩

private theorem evalParMapLoop_sim (prog prog2 : CoreProgram) (b' : Nat)
    (hClo : ∀ cloVal cArgs res, res ≠ .outOfSteps ->
      evalCloStep prog (evalExpr b' prog) cloVal cArgs = res ->
      ∃ bOut, evalCloStep prog2 (evalExpr bOut prog2) cloVal cArgs = res)
    (fVal : Val) (rem acc : List Val) {res : EvalResult}
    (hNe : res ≠ .outOfSteps)
    (h : evalParMapLoop prog (evalExpr b' prog) fVal rem acc = res) :
    ∃ bOut, evalParMapLoop prog2 (evalExpr bOut prog2) fVal rem acc = res := by
  induction rem generalizing acc with
  | nil => exact ⟨0, h⟩
  | cons x xs ih =>
    simp only [evalParMapLoop] at h ⊢
    cases hstep : evalCloStep prog (evalExpr b' prog) fVal [x] with
    | outOfSteps =>
      simp [hstep] at h
      exact absurd h.symm hNe
    | trap r =>
      simp only [hstep] at h; subst h
      rcases hClo fVal [x] (.trap r) (by simp) hstep with ⟨b1, hb1⟩
      exact ⟨b1, by rw [hb1]⟩
    | internalError m =>
      simp only [hstep] at h; subst h
      rcases hClo fVal [x] (.internalError m) (by simp) hstep with ⟨b1, hb1⟩
      exact ⟨b1, by rw [hb1]⟩
    | ok y =>
      simp only [hstep] at h
      rcases hClo fVal [x] (.ok y) (by simp) hstep with ⟨b1, hb1⟩
      rcases ih (y :: acc) h with ⟨b2, hb2⟩
      have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2)
        (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr1 hv1)
        (by simp) hb1
      have hb2' := evalParMapLoop_mono (step2 := evalExpr (max b1 b2) prog2)
        (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr1 hv1)
        fVal xs (y :: acc) hNe hb2
      exact ⟨max b1 b2, by rw [hb1']; exact hb2'⟩

private theorem evalSlotMapDrainLoop_sim (prog prog2 : CoreProgram) (b' : Nat)
    (hClo : ∀ cloVal cArgs res, res ≠ .outOfSteps ->
      evalCloStep prog (evalExpr b' prog) cloVal cArgs = res ->
      ∃ bOut, evalCloStep prog2 (evalExpr bOut prog2) cloVal cArgs = res)
    (fnVal : Val) (slots : List (Int × Option Val)) (acc : Val) {res : EvalResult}
    (hNe : res ≠ .outOfSteps)
    (h : evalSlotMapDrainLoop prog (evalExpr b' prog) fnVal slots acc = res) :
    ∃ bOut, evalSlotMapDrainLoop prog2 (evalExpr bOut prog2) fnVal slots acc = res := by
  induction slots generalizing acc with
  | nil => exact ⟨0, h⟩
  | cons entry rest ih =>
    rcases entry with ⟨gen, optV⟩
    cases optV with
    | none =>
      simp only [evalSlotMapDrainLoop] at h ⊢
      exact ih acc h
    | some v =>
      simp only [evalSlotMapDrainLoop] at h ⊢
      cases hstep : evalCloStep prog (evalExpr b' prog) fnVal [acc, v] with
      | outOfSteps =>
        simp [hstep] at h
        exact absurd h.symm hNe
      | trap r =>
        simp only [hstep] at h; subst h
        rcases hClo fnVal [acc, v] (.trap r) (by simp) hstep with ⟨b1, hb1⟩
        exact ⟨b1, by rw [hb1]⟩
      | internalError m =>
        simp only [hstep] at h; subst h
        rcases hClo fnVal [acc, v] (.internalError m) (by simp) hstep with ⟨b1, hb1⟩
        exact ⟨b1, by rw [hb1]⟩
      | ok acc' =>
        simp only [hstep] at h
        rcases hClo fnVal [acc, v] (.ok acc') (by simp) hstep with ⟨b1, hb1⟩
        rcases ih acc' h with ⟨b2, hb2⟩
        have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2)
          (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr1 hv1)
          (by simp) hb1
        have hb2' := evalSlotMapDrainLoop_mono (step2 := evalExpr (max b1 b2) prog2)
          (fun _ _ _ hr1 hv1 => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr1 hv1)
          fnVal rest acc' hNe hb2
        exact ⟨max b1 b2, by rw [hb1']; exact hb2'⟩

private theorem evalPrimCall_sim (prog prog2 : CoreProgram) (b' : Nat)
    (hClo : ∀ cloVal cArgs res, res ≠ .outOfSteps ->
      evalCloStep prog (evalExpr b' prog) cloVal cArgs = res ->
      ∃ bOut, evalCloStep prog2 (evalExpr bOut prog2) cloVal cArgs = res)
    (op : CorePrimOp) (argVals : List Val) (retTy : Ty) {res : EvalResult}
    (hNe : res ≠ .outOfSteps)
    (h : evalPrimCall prog (evalExpr b' prog) op argVals retTy = res) :
    ∃ bOut, evalPrimCall prog2 (evalExpr bOut prog2) op argVals retTy = res := by
  cases op with
  | vecNew _ | arenaTryGet | slotMapGet | slotMapSet | slotMapRemove | compactSlotMapGet | compactSlotMapSet | compactSlotMapRemove | secMapSet | secMapGet | secMapRemove | gcArenaTryGet | gcArenaSet | taskScope | taskScopeWith | taskSpawn | chanSelect2 | chanSelect2Timeout | consoleReadLineCancel | processRunCancel | processRunBytes | processSpawn | processWriteStdin | processCloseStdin | processReadStdout | processReadStderr | processKill | processWaitCancel | processClose | dirCwd | fileIsDir | fileStat | fileSeek | fileTryLock | envAll | trapCatchPure
  | arrayPop | arrayReplace | arraySlice | arrayTrySlice | sliceTryGet | sliceSub | sliceTrySub | stringSlice | stringTrySlice | strSliceSub | strSliceTrySub =>
    exact ⟨0, h⟩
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
                · simp only [hOob, ite_true] at h ⊢; exact ⟨0, h⟩
                · simp only [hOob] at h ⊢
                  cases hSlot : slots[idx.toNat]? with
                  | none => simp only [hSlot] at h ⊢; exact ⟨0, h⟩
                  | some entry =>
                    rcases entry with ⟨slotGen, mOld⟩
                    cases mOld with
                    | none => simp only [hSlot] at h ⊢; exact ⟨0, h⟩
                    | some oldVal =>
                      simp only [hSlot] at h ⊢
                      by_cases hGen : (slotGen == gen) = true
                      · simp only [hGen, ite_true] at h ⊢
                        cases hc : evalCloStep prog (evalExpr b' prog) fnVal [oldVal] with
                        | outOfSteps => simp [hc] at h; exact absurd h.symm hNe
                        | trap r =>
                          simp only [hc] at h; subst h
                          rcases hClo fnVal [oldVal] (.trap r) (by simp) hc with ⟨b1, hb1⟩
                          exact ⟨b1, by rw [hb1]⟩
                        | internalError m =>
                          simp only [hc] at h; subst h
                          rcases hClo fnVal [oldVal] (.internalError m) (by simp) hc with ⟨b1, hb1⟩
                          exact ⟨b1, by rw [hb1]⟩
                        | ok nv =>
                          simp only [hc] at h; subst h
                          rcases hClo fnVal [oldVal] (.ok nv) (by simp) hc with ⟨b1, hb1⟩
                          exact ⟨b1, by rw [hb1]⟩
                      · simp only [hGen] at h ⊢; exact ⟨0, h⟩
              | cons _ _ => exact ⟨0, h⟩
            | nil => exact ⟨0, h⟩
          | _ => exact ⟨0, h⟩
        | nil => exact ⟨0, h⟩
      | _ => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩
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
                · simp only [hOob, ite_true] at h ⊢; exact ⟨0, h⟩
                · simp only [hOob] at h ⊢
                  cases hSlot : slots[idx.toNat]? with
                  | none => simp only [hSlot] at h ⊢; exact ⟨0, h⟩
                  | some entry =>
                    rcases entry with ⟨slotGen, mOld⟩
                    cases mOld with
                    | none => simp only [hSlot] at h ⊢; exact ⟨0, h⟩
                    | some oldVal =>
                      simp only [hSlot] at h ⊢
                      by_cases hGen : (slotGen == gen) = true
                      · simp only [hGen, ite_true] at h ⊢
                        cases hc : evalCloStep prog (evalExpr b' prog) fnVal [oldVal] with
                        | outOfSteps => simp [hc] at h; exact absurd h.symm hNe
                        | trap r =>
                          simp only [hc] at h; subst h
                          rcases hClo fnVal [oldVal] (.trap r) (by simp) hc with ⟨b1, hb1⟩
                          exact ⟨b1, by rw [hb1]⟩
                        | internalError m =>
                          simp only [hc] at h; subst h
                          rcases hClo fnVal [oldVal] (.internalError m) (by simp) hc with ⟨b1, hb1⟩
                          exact ⟨b1, by rw [hb1]⟩
                        | ok nv =>
                          simp only [hc] at h; subst h
                          rcases hClo fnVal [oldVal] (.ok nv) (by simp) hc with ⟨b1, hb1⟩
                          exact ⟨b1, by rw [hb1]⟩
                      · simp only [hGen] at h ⊢; exact ⟨0, h⟩
              | cons _ _ => exact ⟨0, h⟩
            | nil => exact ⟨0, h⟩
          | _ => exact ⟨0, h⟩
        | nil => exact ⟨0, h⟩
      | _ => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩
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
            | nil => exact evalSlotMapDrainLoop_sim prog prog2 b' hClo fnVal slots initVal hNe h
            | cons _ _ => exact ⟨0, h⟩
          | nil => exact ⟨0, h⟩
        | nil => exact ⟨0, h⟩
      | _ => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩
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
            | nil => exact evalSlotMapDrainLoop_sim prog prog2 b' hClo fnVal slots initVal hNe h
            | cons _ _ => exact ⟨0, h⟩
          | nil => exact ⟨0, h⟩
        | nil => exact ⟨0, h⟩
      | _ => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩
  | parJoin =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons fVal rest =>
      cases rest with
      | cons gVal rest2 =>
        cases rest2 with
        | nil =>
          simp only at h ⊢
          cases h1 : evalCloStep prog (evalExpr b' prog) fVal [.unit] with
          | outOfSteps => simp [h1] at h; exact absurd h.symm hNe
          | trap r =>
            simp only [h1] at h; subst h
            rcases hClo fVal [.unit] (.trap r) (by simp) h1 with ⟨b1, hb1⟩
            exact ⟨b1, by rw [hb1]⟩
          | internalError m =>
            simp only [h1] at h; subst h
            rcases hClo fVal [.unit] (.internalError m) (by simp) h1 with ⟨b1, hb1⟩
            exact ⟨b1, by rw [hb1]⟩
          | ok v1 =>
            simp only [h1] at h
            rcases hClo fVal [.unit] (.ok v1) (by simp) h1 with ⟨b1, hb1⟩
            cases h2 : evalCloStep prog (evalExpr b' prog) gVal [.unit] with
            | outOfSteps => simp [h2] at h; exact absurd h.symm hNe
            | trap r =>
              simp only [h2] at h; subst h
              rcases hClo gVal [.unit] (.trap r) (by simp) h2 with ⟨b2, hb2⟩
              have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr hv) (by simp) hb1
              have hb2' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr hv) (by simp) hb2
              exact ⟨max b1 b2, by rw [hb1', hb2']⟩
            | internalError m =>
              simp only [h2] at h; subst h
              rcases hClo gVal [.unit] (.internalError m) (by simp) h2 with ⟨b2, hb2⟩
              have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr hv) (by simp) hb1
              have hb2' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr hv) (by simp) hb2
              exact ⟨max b1 b2, by rw [hb1', hb2']⟩
            | ok v2 =>
              simp only [h2] at h; subst h
              rcases hClo gVal [.unit] (.ok v2) (by simp) h2 with ⟨b2, hb2⟩
              have hb1' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr hv) (by simp) hb1
              have hb2' := evalCloStep_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr hv) (by simp) hb2
              exact ⟨max b1 b2, by rw [hb1', hb2']⟩
        | cons _ _ => exact ⟨0, h⟩
      | nil => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩
  | parMap =>
    unfold evalPrimCall at h ⊢
    cases argVals with
    | cons aVal rest =>
      cases aVal with
      | array elems =>
        cases rest with
        | cons fVal rest2 =>
          cases rest2 with
          | nil => exact evalParMapLoop_sim prog prog2 b' hClo fVal elems [] hNe h
          | cons _ _ => exact ⟨0, h⟩
        | nil => exact ⟨0, h⟩
      | _ => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩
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
                  cases hinit : rootVals.foldlM (fun x r => evalGcAddNode oldUid elems.length x.1 x.2.1 x.2.2 r) ([], [], []) with
                  | error er => simp [hinit] at h; exact ⟨0, by simp [h]⟩
                  | ok st0 =>
                    rcases st0 with ⟨fwd0, ord0, q0⟩
                    simp only [hinit] at h
                    cases hbfs : evalGcBfs prog (evalExpr b' prog) oldUid elems chFn (elems.length + rootVals.length + 16) fwd0 ord0 q0 with
                    | error er =>
                      simp only [hbfs] at h; subst h
                      rcases evalGcBfs_sim prog prog2 b' hClo oldUid elems chFn _ _ _ _ (by intro heq; injection heq with ho; exact hNe ho) hbfs with ⟨b1, hb1⟩
                      exact ⟨b1, by dsimp only; rw [hb1]⟩
                    | ok bfsRes =>
                      rcases bfsRes with ⟨fwdFin, ordFin⟩
                      simp only [hbfs] at h
                      rcases evalGcBfs_sim prog prog2 b' hClo oldUid elems chFn _ _ _ _ (by simp) hbfs with ⟨b1, hb1⟩
                      cases hbn : evalGcBuildNew prog (evalExpr b' prog) elems rmFn (.gcRemapFn oldUid (oldUid + 1000003) fwdFin) ordFin [] with
                      | error er =>
                        simp only [hbn] at h; subst h
                        rcases evalGcBuildNew_sim prog prog2 b' hClo elems rmFn _ _ _ (by intro heq; injection heq with ho; exact hNe ho) hbn with ⟨b2, hb2⟩
                        have hb1' := evalGcBfs_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr hv) oldUid elems chFn _ _ _ _ (by simp) hb1
                        have hb2' := evalGcBuildNew_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr hv) elems rmFn _ _ _ (by intro heq; injection heq with ho; exact hNe ho) hb2
                        exact ⟨max b1 b2, by dsimp only; rw [hb1']; dsimp only; rw [hb2']⟩
                      | ok newElems =>
                        simp only [hbn] at h
                        rcases evalGcBuildNew_sim prog prog2 b' hClo elems rmFn _ _ _ (by simp) hbn with ⟨b2, hb2⟩
                        have hb1' := evalGcBfs_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_left b1 b2) hr hv) oldUid elems chFn _ _ _ _ (by simp) hb1
                        have hb2' := evalGcBuildNew_mono (step2 := evalExpr (max b1 b2) prog2) (fun _ _ _ hr hv => evalExpr_budget_monotone (Nat.le_max_right b1 b2) hr hv) elems rmFn _ _ _ (by simp) hb2
                        exact ⟨max b1 b2, by dsimp only; rw [hb1']; dsimp only; rw [hb2']; exact h⟩
                | cons _ _ => exact ⟨0, h⟩
              | nil => exact ⟨0, h⟩
            | nil => exact ⟨0, h⟩
          | _ => exact ⟨0, h⟩
        | nil => exact ⟨0, h⟩
      | _ => exact ⟨0, h⟩
    | nil => exact ⟨0, h⟩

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
      | primCall op args retTy =>
        simp only [evalExpr] at hEval
        cases hat : evalAtoms env1 args [] with
        | error er =>
          simp only [hat] at hEval
          exact ⟨1, by simp only [evalExpr, ← evalAtoms_envEquiv hEnv hVars, hat]; exact hEval⟩
        | ok argVals =>
          simp only [hat] at hEval
          have hCloSim : ∀ cloVal cArgs res', res' ≠ .outOfSteps ->
              evalCloStep prog (evalExpr b' prog) cloVal cArgs = res' ->
              ∃ bOut, evalCloStep (insertProgramDrops prog) (evalExpr bOut (insertProgramDrops prog)) cloVal cArgs = res' := by
            intro cloVal cArgs res' hNe' hStep
            unfold evalCloStep at hStep ⊢
            cases cloVal with
            | closure cloName capVals =>
              simp only at hStep ⊢
              cases hclo : lookupClo cloName prog.closures with
              | none =>
                simp only [hclo] at hStep
                exact ⟨0, by simp only [lookupClo_insertProgramDrops, hclo]; exact hStep⟩
              | some clo =>
                simp only [hclo] at hStep
                have hCloVars : ExprVars notDropName clo.body := hProg.2 clo (lookupClo_mem hclo)
                have hP : (insertCloDrops prog clo).params = clo.params := rfl
                have hC : (insertCloDrops prog clo).captures = clo.captures := rfl
                by_cases hAr : (capVals.length != clo.captures.length || cArgs.length != clo.params.length) = true
                · simp only [hAr, ↓reduceIte] at hStep
                  exact ⟨0, by simp only [lookupClo_insertProgramDrops, hclo, Option.map_some, hP, hC, hAr, ↓reduceIte]; exact hStep⟩
                · simp only [hAr, Bool.false_eq_true, ↓reduceIte] at hStep
                  let callEnv := (clo.params.map Prod.fst).zip cArgs ++ (clo.captures.map Prod.fst).zip capVals
                  rcases evalCloDrops_body prog clo callEnv res' hCloVars hNe'
                    (fun fuel liveIn => ih fuel liveIn 0 clo.body callEnv callEnv res' hCloVars (EnvEquiv.refl _ _) hNe' hStep)
                    with ⟨bBody, hBody⟩
                  exact ⟨bBody, by
                    simp only [lookupClo_insertProgramDrops, hclo, Option.map_some, hP, hC, hAr, Bool.false_eq_true, ↓reduceIte]
                    exact hBody⟩
            | gcRemapFn _ _ _ => exact ⟨0, hStep⟩
            | _ => exact ⟨0, hStep⟩
          rcases evalPrimCall_sim prog (insertProgramDrops prog) b' hCloSim op argVals retTy hNe hEval with ⟨bOut, hbOut⟩
          exact ⟨bOut + 1, by simp only [evalExpr, ← evalAtoms_envEquiv hEnv hVars, hat]; exact hbOut⟩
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
          | gcRemapFn _ _ _ =>
            exact ⟨1, by simp only [evalExpr, hCalEq, hc, ← evalAtoms_envEquiv hEnv hVars.2]; exact hEval⟩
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
      | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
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

/-- Field index of a projection step (ignoring constructor tag because `Eval.ctorProj` and
    `LlvmEmit.ctorProj` load field `idx` regardless of tag on untyped Core IR — `C2-S1-4`). -/
def FieldStep.index : FieldStep -> Nat
  | .tuple i | .record i | .ctor _ i => i

/-- True iff two field paths inside the same container overlap at runtime (identical field index,
    ancestor of, or descendant of — catches cross-tag `.ctor 0 i` vs `.ctor 1 i` and cross-kind
    `.tuple i` vs `.record i` aliasing on untyped Core IR, `C2-S1-4`!). -/
def pathsOverlap : List FieldStep -> List FieldStep -> Bool
  | [], _ => true
  | _, [] => true
  | s1 :: r1, s2 :: r2 => s1.index == s2.index && pathsOverlap r1 r2

/-- A tracked borrow/projection capability pointing to `(rootOwner, path)` inside container
    `rootOwner`. `canConsume = true` ONLY for unique, non-unknown field projections out of
    owned/consumable containers (`recordProj`, `tupleProj`, `ctorProj`); `canConsume = false` for
    shared `.borrowVal` references and joined/multi-origin borrows (which can NEVER be `.dropVal`'d
    or `.takeOwned`'d). `hasUnknown = true` remembers that this slot may ALSO alias an untracked
    caller-owned/external borrow (`REG5-1`). -/
structure SlotCap where
  slotName : String
  rootOwner : String
  path : List FieldStep
  canConsume : Bool := true
  hasUnknown : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Lexical-slot + monotonic-consumed tree-capability state for tracked `.borrow` variables:
    - `slots`: lexically in-scope projected/borrowed variables (NEVER erased when an owner leaves
      `H` or a field is consumed, so dead slots are NEVER confused with caller-owned borrow params;
      popped ONLY when the `.borrow` `letVal` exits lexical scope, while escaped borrow origins
      travel out via `SlotProv`!).
    - `consumed`: EVERY `(rootOwner, path)` already consumed via `.takeOwned`/`.dropVal`
      (strictly monotonic across sequential statements and control-flow joins). -/
structure SlotState where
  slots : List SlotCap
  consumed : List (String × List FieldStep)
  deriving Repr, BEq

def SlotState.empty : SlotState := { slots := [], consumed := [] }

/-- Borrow provenance origin `(rootOwner, path, canConsume)` and flat-bottomed provenance lattice:
    - `origins`: tracked local-owned origins `(rootOwner, path, canConsume)`.
    - `hasUnknown`: `false` with `origins = []` (`SlotProv.bottom`) is reserved EXCLUSIVELY for
      diverging expressions (`.trap` and all-diverging `letVal`/`caseBool`/`caseInt`, the true
      join identity `⊥` in `caseBool`/`caseInt`). Every returning expression with no tracked local
      borrow origins (non-borrow values, literals, owned moves, caller-owned borrows, opaque
      results) carries `SlotProv.opaque` (`{ origins := [], hasUnknown := true }`), making it
      structurally impossible for ANY returning constructor (typed or untyped!) to collapse to join
      identity alongside a consumable projection (`REG5-1`, `REG6-1`)! -/
abbrev SlotOrigin := String × List FieldStep × Bool

structure SlotProv where
  origins : List SlotOrigin
  hasUnknown : Bool := false
  deriving Repr, BEq

def SlotProv.bottom : SlotProv := { origins := [], hasUnknown := false }

def SlotProv.opaque : SlotProv := { origins := [], hasUnknown := true }

/-- Normalize provenance: a unique single origin with `hasUnknown = false` preserves its
    `canConsume` capability, whereas any multi-origin OR unknown-tainted provenance forces
    `canConsume := false` on every origin so ambiguous borrows can NEVER be `.dropVal`'d or
    `.takeOwned`'d (`REG5-1`, `REG6-1`). -/
def normalizeProv (P : SlotProv) : SlotProv :=
  if !P.hasUnknown && P.origins.length == 1 then P
  else { P with origins := P.origins.map fun (o, p, _) => (o, p, false) }

theorem normalizeProv_bottom : normalizeProv SlotProv.bottom = SlotProv.bottom := rfl

theorem normalizeProv_opaque : normalizeProv SlotProv.opaque = SlotProv.opaque := rfl

theorem normalizeProv_idem (P : SlotProv) : normalizeProv (normalizeProv P) = normalizeProv P := by
  unfold normalizeProv
  cases h : (!P.hasUnknown && P.origins.length == 1) with
  | true => simp [h]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, h]
    cases P with
    | mk os unk =>
      dsimp only
      congr 1
      rw [List.map_map]; rfl

theorem normalizeProv_all_false (P : SlotProv)
    (hAll : ∀ o p cc, (o, p, cc) ∈ P.origins -> cc = false) : normalizeProv P = P := by
  cases P with
  | mk os unk =>
    have hMap : os.map (fun (o, p, _) => (o, p, false)) = os := by
      induction os with
      | nil => rfl
      | cons x rest ih =>
        rcases x with ⟨o, p, cc⟩
        have hcc : cc = false := hAll o p cc (List.Mem.head _)
        subst hcc
        simp only [List.map_cons]
        congr 1
        exact ih (fun o' p' cc' hm => hAll o' p' cc' (List.Mem.tail _ hm))
    unfold normalizeProv
    split
    · rfl
    · dsimp only; rw [hMap]

theorem mem_normalizeProv_iff {P : SlotProv} {o : String} {p : List FieldStep} :
    (∃ cc, (o, p, cc) ∈ (normalizeProv P).origins) ↔ (∃ cc, (o, p, cc) ∈ P.origins) := by
  unfold normalizeProv
  split
  · exact Iff.rfl
  · constructor
    · rintro ⟨cc, hm⟩
      rcases List.mem_map.mp hm with ⟨⟨o', p', cc'⟩, hin, heq⟩
      injection heq with ho hrest
      injection hrest with hp _
      subst ho; subst hp
      exact ⟨cc', hin⟩
    · rintro ⟨cc, hm⟩
      exact ⟨false, List.mem_map.mpr ⟨(o, p, cc), hm, rfl⟩⟩

theorem normalizeProv_hasUnknown (P : SlotProv) : (normalizeProv P).hasUnknown = P.hasUnknown := by
  unfold normalizeProv; split <;> rfl

theorem normalizeProv_origins_nil_iff (P : SlotProv) :
    (normalizeProv P).origins = [] ↔ P.origins = [] := by
  unfold normalizeProv; split
  · exact Iff.rfl
  · exact List.map_eq_nil_iff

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

/-- True iff EVERY tracked borrow origin `(o, p, cc) ∈ P.origins` is live and unconsumed under `(H, st)`. -/
def provIsValid (H : List String) (st : SlotState) (P : SlotProv) : Prop :=
  ∀ o p cc, (o, p, cc) ∈ P.origins ->
    slotIsValid H st { slotName := "", rootOwner := o, path := p, canConsume := cc } = true

/-- Conservative provenance inclusion across branches: every `(o, p)` in `P_sub.origins` is tracked
    in `P_sup.origins`, `P_sup` never upgrades `canConsume` from `false` to `true`, AND unknown
    provenance propagates (`P_sub.hasUnknown = true -> P_sup.hasUnknown = true`) (`REG5-1`). -/
def provSub (P_sub P_sup : SlotProv) : Prop :=
  (P_sub.hasUnknown = true -> P_sup.hasUnknown = true) ∧
  (∀ o p cc, (o, p, cc) ∈ P_sub.origins -> ∃ cc', (o, p, cc') ∈ P_sup.origins ∧ (cc' = true -> cc = true))

theorem provSub_bottom (P : SlotProv) : provSub SlotProv.bottom P :=
  ⟨(fun h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem provSub_refl (P : SlotProv) : provSub P P :=
  ⟨id, fun _ _ cc h => ⟨cc, h, id⟩⟩

theorem provSub_nonEmptyOrUnk {P_sub P_sup : SlotProv}
    (hSub : provSub P_sub P_sup)
    (hNE : P_sub.origins ≠ [] ∨ P_sub.hasUnknown = true) :
    P_sup.origins ≠ [] ∨ P_sup.hasUnknown = true := by
  rcases hNE with hNe | hUnk
  · left
    cases hOs : P_sub.origins with
    | nil => exact absurd hOs hNe
    | cons x _ =>
      rcases x with ⟨o, p, cc⟩
      rcases hSub.2 o p cc (hOs ▸ List.Mem.head _) with ⟨_, hInSup, _⟩
      intro hNil; rw [hNil] at hInSup; cases hInSup
  · exact Or.inr (hSub.1 hUnk)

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
    - Lexical slot scope is preserved identically (`S_out.slots = S_in.slots ∧ S_br.slots = S_in.slots`),
    - Every consumed field from ANY branch stays permanently consumed (`S_br.consumed ⊆ S_out.consumed`). -/
def slotStateValidJoin (S_in S_out S_br : SlotState) : Prop :=
  S_out.slots = S_in.slots ∧ S_br.slots = S_in.slots ∧
  (∀ cp ∈ S_br.consumed, cp ∈ S_out.consumed)

/-- Resolve ALL `(rootOwner, path, canConsume)` targets of atom `a` plus `hasUnknown`:
    - Owned handle in `H`: `{ origins := [(n, [], true)], hasUnknown := false }`,
    - Tracked slot(s) in `st.slots`: preserves all origins and any `hasUnknown` flag,
    - Untracked variable (caller-owned borrow param) or literal: `{ origins := [], hasUnknown := true }`. -/
def resolveSlotTargets (H : List String) (st : SlotState) : Atom -> SlotProv
  | .var n _ =>
    if H.contains n then { origins := [(n, [], true)], hasUnknown := false }
    else
      let cs := st.slots.filter (fun c => c.slotName == n)
      if cs.isEmpty then { origins := [], hasUnknown := true }
      else
        { origins := cs.map (fun c => (c.rootOwner, c.path, c.canConsume))
        , hasUnknown := cs.any (fun c => c.hasUnknown) }
  | _ => { origins := [], hasUnknown := true }

/-- True iff a `CoreIr` type `t` can hold a borrowed reference or closure (directly or inside
    any container/ADT/record/array/arena/tuple). Fails CLOSED (`true`) on fuel exhaustion or
    unrecognized nominal type (`C2-S1-3`). -/
def tyCanCarryBorrowCore (prog : CoreProgram) (t : Ty) : Bool :=
  let rec go (fuel : Nat) (visited : List String) (ty : Ty) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .string | .unit | .console | .file
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ | .scope => false
      | .borrow _ | .slice _ | .strSlice | .fn _ _ => true
      | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e
      | .sender e | .receiver e | .reply e | .awaiter e => go fuel' visited e
      | .secondaryMap _ v => go fuel' visited v
      | .reqSender q r | .reqReceiver q r => go fuel' visited q || go fuel' visited r
      | .tuple es => es.any (go fuel' visited)
      | .record mn =>
        if visited.contains mn then false
        else
          match prog.records.find? (fun r => r.monoName == mn) with
          | some mrec => mrec.fields.any (fun (_, ft) => go fuel' (mn :: visited) ft)
          | none => true
      | .adt mn =>
        if visited.contains mn then false
        else
          match prog.adts.find? (fun a => a.monoName == mn) with
          | some madt =>
            match madt.repr with
            | .fieldlessEnum => false
            | .unboxedWrapper inner => go fuel' (mn :: visited) inner
            | .unboxedTagged => madt.ctors.any (fun c => c.fields.any (go fuel' (mn :: visited)))
          | none => true
  go 64 [] t

private theorem tyCanCarryBorrowCore_of_isBorrow (prog : CoreProgram) (t : Ty)
    (hB : t.isBorrow = true) : tyCanCarryBorrowCore prog t = true := by
  cases t <;> simp [Ty.isBorrow] at hB
  rfl

/-- True iff the declared field type of projecting `step` from `t` (on nominal `mn?`) is `.borrow _`
    (so the container does NOT own that field and projecting it can NEVER yield `canConsume = true`,
    `C2-S1-1` model gap!). Fails CLOSED (`true`) if the nominal type, ctor tag, or field index is missing. -/
def projFieldIsDeclaredBorrow (prog : CoreProgram) (t : Atom) (mn? : Option String)
    (step : FieldStep) : Bool :=
  match step with
  | .tuple idx =>
    match t.ty.unborrow with
    | .tuple ts => match ts[idx]? with | some ft => ft.isBorrow | none => true
    | _ => true
  | .record idx =>
    match mn?, t.ty.unborrow with
    | some mn, .record rn =>
      if rn != mn then true
      else
        match prog.records.find? (fun r => r.monoName == mn) with
        | some mrec => match mrec.fields[idx]? with | some (_, ft) => ft.isBorrow | none => true
        | none => true
    | _, _ => true
  | .ctor tag idx =>
    match mn?, t.ty.unborrow with
    | some mn, .adt an =>
      if an != mn then true
      else
        match prog.adts.find? (fun a => a.monoName == mn) with
        | some madt =>
          match madt.ctors.find? (fun c => c.tag == tag) with
          | some c =>
            match c.fields[idx]? with
            | some ft =>
              ft.isBorrow ||
              madt.ctors.any (fun c' => match c'.fields[idx]? with | some ft' => ft'.isBorrow | none => false)
            | none => true
          | none => true
        | none => true
    | _, _ => true

/-- Stored/captured borrow origins recorded on an owned variable `a` in `st.slots` (`canConsume := false`). -/
def storedSlotsOf (st : SlotState) : Atom -> List SlotOrigin
  | .var n _ =>
    (st.slots.filter (fun c => c.slotName == n)).map fun c => (c.rootOwner, c.path, false)
  | _ => []

/-- Provenance of projecting field `step` from atom `t` (respecting declared `.borrow` fields
    so borrowed fields inside owned containers NEVER gain `canConsume = true`, `C2-S1-1`!, and
    inheriting any stored-borrow origins recorded on `t`, `C2-S1-3`!). -/
def projProv (prog : CoreProgram) (H : List String) (st : SlotState) (t : Atom)
    (mn? : Option String) (step : FieldStep) : SlotProv :=
  let r := resolveSlotTargets H st t
  let fBorrow := projFieldIsDeclaredBorrow prog t mn? step
  let extraStored :=
    match t with
    | .var n _ => if H.contains n then storedSlotsOf st t else []
    | _ => []
  { origins := (r.origins.map fun (o, p, cc) => (o, p ++ [step], cc && !fBorrow)) ++ extraStored
  , hasUnknown := r.hasUnknown || fBorrow }

/-- Provenance of `.borrowVal t _` (or borrowing an argument into a call returning `.borrow`):
    all origins carry `canConsume := false` so shared borrows can NEVER be dropped or taken;
    also inherits any stored/captured borrow dependencies recorded on `t` (`C2-S1-3`). -/
def borrowProv (H : List String) (st : SlotState) (t : Atom) : SlotProv :=
  let r := resolveSlotTargets H st t
  let extraStored :=
    match t with
    | .var n _ => if H.contains n then storedSlotsOf st t else []
    | _ => []
  { origins := (r.origins.map fun (o, p, _) => (o, p, false)) ++ extraStored
  , hasUnknown := r.hasUnknown }

/-- Single-atom borrow origins carried into an aggregate/closure/call result (`C2-S1-3`):
    - `.borrow` atoms contribute all their `(borrowProv H st a).origins`,
    - non-borrow owned atoms contribute all their stored/captured borrow slots `storedSlotsOf st a`. -/
def atomCarriedOrigins (H : List String) (st : SlotState) (a : Atom) : List SlotOrigin :=
  if a.ty.isBorrow then (borrowProv H st a).origins
  else storedSlotsOf st a

/-- Provenance of a non-borrow expression of type `resTy` constructed from `atoms`
    (`makeClosure`, `makeTuple`, `makeRecord`, `makeCtor`, `makeArray`, `recordSetInPlace`,
    `arraySet`, `arraySwap`, `callDirect`/`callForeign`/`callClosure`, `cloneVal`, `takeOwned`,
    and non-borrow `.atom` moves — `C2-S1-3`!).
    Returns `SlotProv.opaque` whenever `tyCanCarryBorrowCore prog resTy = false` (scalars, `String`,
    purely owned structs), and tracks all carried borrow origins with `canConsume := false`,
    `hasUnknown := true` whenever `resTy` can hold borrows or closures! -/
def carriedBorrowProv (prog : CoreProgram) (H : List String) (st : SlotState)
    (resTy : Ty) (atoms : List Atom) : SlotProv :=
  if tyCanCarryBorrowCore prog resTy then
    { origins := atoms.flatMap (atomCarriedOrigins H st), hasUnknown := true }
  else
    SlotProv.opaque

/-- Provenance of `.atom a`:
    - Owned moves (`prog.needsDrop t = true`) transfer ownership and have `SlotProv.opaque`,
    - Non-drop `.var v _` aliasing a live owned handle in `H` tracks `[(v, [], false)]` (`REG4-2`),
    - Tracked borrow slots propagate ALL their `SlotCap`s + `hasUnknown`,
    - Caller-owned borrow params (absent from `H` and `st.slots`) and literals carry `SlotProv.opaque` (`REG5-1`, `REG6-1`). -/
def atomProv (prog : CoreProgram) (H : List String) (st : SlotState) : Atom -> SlotProv
  | .var v t =>
    if prog.needsDrop t then SlotProv.opaque
    else if H.contains v then
      let extra := storedSlotsOf st (.var v t)
      { origins := (v, [], false) :: extra, hasUnknown := !extra.isEmpty }
    else
      let cs := st.slots.filter (fun c => c.slotName == v)
      if cs.isEmpty then SlotProv.opaque
      else
        { origins := cs.map (fun c => (c.rootOwner, c.path, c.canConsume))
        , hasUnknown := cs.any (fun c => c.hasUnknown) }
  | _ => SlotProv.opaque

/-- Bind a `letVal` binder `name` directly from `rhs`'s semantic borrow provenance `P`:
    - For `.borrow` binders: preserves `canConsume` and `hasUnknown` (closing `REG4-1`, `REG4-2`, `REG5-1`),
    - For non-borrow binders whose type can carry borrows/closures (`tyCanCarryBorrowCore prog ty = true`):
      records every stored/captured borrow origin with `canConsume := false, hasUnknown := true` (`C2-S1-3`!),
    - For all other non-borrow binders (`Int`, `String`, purely-owned records): no-op! -/
def bindSlotProv (prog : CoreProgram) (st : SlotState) (name : String) (ty : Ty) (P : SlotProv) : SlotState :=
  if ty.isBorrow then
    let Pn := normalizeProv P
    let newCaps := Pn.origins.map fun (o, p, cc) =>
      { slotName := name, rootOwner := o, path := p, canConsume := cc, hasUnknown := Pn.hasUnknown }
    { st with slots := newCaps ++ st.slots }
  else if tyCanCarryBorrowCore prog ty then
    let Pn := normalizeProv P
    let newCaps := Pn.origins.map fun (o, p, _) =>
      { slotName := name, rootOwner := o, path := p, canConsume := false, hasUnknown := true }
    { st with slots := newCaps ++ st.slots }
  else st

/-- Exit a `letVal name ty rhs body` lexical scope: pops local slots named `name` whenever `ty`
    could have bound slots (`ty.isBorrow || tyCanCarryBorrowCore prog ty`), preserving every outer
    slot and every consumed path in `st.consumed` verbatim. -/
def exitLetSlotState (prog : CoreProgram) (name : String) (ty : Ty) (st : SlotState) : SlotState :=
  if ty.isBorrow || tyCanCarryBorrowCore prog ty then
    { slots := st.slots.filter (fun c => c.slotName != name), consumed := st.consumed }
  else st

/-- Exact single-atom heap transition (`REG6-2`):
    - Forbids consuming/returning any dead tracked borrow slot (`atomNotDeadSlot H st a`),
    - Forbids passing a type-punned borrow `.var u (.borrow _)` aliasing a partially-consumed
      owned handle `"u" ∈ H` (`provIsValid H st (borrowProv H st a)`),
    - Moving a drop-requiring owned handle requires `n ∈ H ∧ noConsumedFields st n` and removes `n` from `H`. -/
def HeapConsumeAtom (prog : CoreProgram) (H : List String) (st : SlotState) (a : Atom)
    (H' : List String) : Prop :=
  atomNotDeadSlot H st a ∧
  provIsValid H st (borrowProv H st a) ∧
  match a with
  | .var n t =>
    if prog.needsDrop t then n ∈ H ∧ noConsumedFields st n ∧ H' = H.filter (· != n)
    else H' = H
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _ | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => H' = H

/-- Non-consuming read-liveness check for tag reads and projection targets:
    requires `a` to be neither a dead borrow slot nor a moved owned handle. -/
def HeapReadAtom (prog : CoreProgram) (H : List String) (st : SlotState) (a : Atom) : Prop :=
  atomNotDeadSlot H st a ∧
  match a with
  | .var n t => prog.needsDrop t = true → n ∈ H
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _ | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => True

/-- Field-level projection read-liveness check (`.tupleProj`, `.recordProj`, `.ctorProj`):
    checks `HeapReadAtom` AND forbids reading any field `(owner, basePath ++ [step])` across ALL
    possible origins of `a` that overlaps an already-consumed path in `st.consumed` (`REG3B-2`). -/
def HeapReadProjField (prog : CoreProgram) (H : List String) (st : SlotState)
    (a : Atom) (step : FieldStep) : Prop :=
  HeapReadAtom prog H st a ∧
  ∀ owner basePath cc, (owner, basePath, cc) ∈ (resolveSlotTargets H st a).origins ->
    ∀ cp, (owner, cp) ∈ st.consumed -> pathsOverlap cp (basePath ++ [step]) = false

/-- Whole-container read-liveness check for operations that inspect every field of a container
    (`.cloneVal`, `.borrowVal`, `.callClosure` callee):
    forbids dead borrow slots (`atomNotDeadSlot`), partially-destructured owned containers, AND
    type-punned `H.contains` borrow aliases of partially-destructured containers (`REG5-2`)! -/
def HeapReadWholeAtom (prog : CoreProgram) (H : List String) (st : SlotState) (a : Atom) : Prop :=
  atomNotDeadSlot H st a ∧
  provIsValid H st (borrowProv H st a) ∧
  match a with
  | .var n t => prog.needsDrop t = true → n ∈ H ∧ noConsumedFields st n
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _ | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => True

/-- Single-atom transition for `.takeOwned` and `.dropVal` with tree capability tracking:
    - **Owned handle (`t.isBorrow = false ∧ n ∈ H`):** requires zero partially-consumed child fields
      (`noConsumedFields st n`), removes `n` from `H`, and keeps `st` intact (so any existing
      slots pointing into `n` immediately fail `slotIsValid H' st`!).
    - **Unique projected `.borrow` slot (`t.isBorrow = true ∧ n ∉ H`):** requires a UNIQUE tracked
      `c ∈ st.slots` with `c.slotName = n`, `c.canConsume = true`, and `slotIsValid H st c = true`;
      appends `(c.rootOwner, c.path)` to `st.consumed` (immediately invalidating `c`, every alias,
      every descendant, and every ancestor via `slotIsValid` while keeping disjoint sibling fields valid!). -/
def HeapConsumeSlotOrOwned (H : List String) (st : SlotState) (a : Atom)
    (H' : List String) (st' : SlotState) : Prop :=
  match a with
  | .var n t =>
    (t.isBorrow = false ∧ n ∈ H ∧ noConsumedFields st n ∧
      H' = H.filter (· != n) ∧ st' = st) ∨
    (t.isBorrow = true ∧ n ∉ H ∧
      (∃ c ∈ st.slots, c.slotName = n ∧ c.canConsume = true ∧ slotIsValid H st c = true ∧
        (∀ c' ∈ st.slots, c'.slotName = n -> c' = c) ∧
        H' = H ∧
        st' = { st with consumed := (c.rootOwner, c.path) :: st.consumed }))
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _ | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit =>
    H' = H ∧ st' = st

/-- Unconditional single-atom heap removal (used by `.freeShallow`):
    requires an owned (`t.isBorrow = false`) container handle live in `H` (forbidding double-free
    AND type-punned `.borrow` shallow-frees!) and removes it, automatically invalidating all tracked
    slots pointing into it (since `rootOwner ∉ H'`). -/
def HeapConsumeAtomUncond (H : List String) (a : Atom) (H' : List String) : Prop :=
  match a with
  | .var n t => t.isBorrow = false ∧ n ∈ H ∧ H' = H.filter (· != n)
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _ | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => H' = H

inductive HeapConsumeAtomsSeq (prog : CoreProgram) :
    List String -> SlotState -> List Atom -> List String -> Prop where
  | nil {H st} : HeapConsumeAtomsSeq prog H st [] H
  | cons {H H1 H2 st a rest} :
      HeapConsumeAtom prog H st a H1 ->
      HeapConsumeAtomsSeq prog H1 st rest H2 ->
      HeapConsumeAtomsSeq prog H st (a :: rest) H2

/-- Uniform multi-atom heap transition with pre/post-move borrow aliasing protection (`REG6-2`):
    1. Consumes every atom sequentially via `HeapConsumeAtomsSeq` (catching double moves, moves of
       partially-consumed containers, dead borrow slots, and type-punned borrows of partially-
       consumed containers), AND
    2. Requires EVERY non-drop (borrow) operand `a ∈ args` to remain valid in post-move `H'` under
       its pre-move provenance `borrowProv H st a` (blocking BOTH move-then-borrow AND
       borrow-then-move aliasing uniformly across all multi-atom `CoreExpr` constructors!). -/
def HeapConsumeAtoms (prog : CoreProgram) (H : List String) (st : SlotState)
    (args : List Atom) (H' : List String) : Prop :=
  HeapConsumeAtomsSeq prog H st args H' ∧
  ∀ a ∈ args, prog.needsDrop a.ty = false -> provIsValid H' st (borrowProv H st a)

/-- True iff field `idx` of monomorphic record `mn` in `prog` requires a drop (fails CLOSED `true`
    when `mn` or `idx` is missing, so an unrecognized record update can NEVER skip dropping!). -/
def recordFieldNeedsDrop (prog : CoreProgram) (mn : String) (idx : Nat) : Bool :=
  match prog.records.find? (fun r => r.monoName == mn) with
  | some mrec =>
    match mrec.fields[idx]? with
    | some (_, ft) => prog.needsDrop ft
    | none => true
  | none => true

/-- Exact heap transition for `.recordSetInPlace t mn idx v ty` (`C2-S1-6`):
    - `t` MUST be a live owned non-borrow record handle (`n ∈ H`, `prog.needsDrop ty = true`),
      not holding any dead stored borrows (`atomNotDeadSlot H st t`),
    - If field `idx` of `mn` requires a drop (`recordFieldNeedsDrop prog mn idx = true`), the old
      heap value at `(n, [.record idx])` MUST ALREADY be consumed (via prior `dropVal` on a leaf
      update or `takeOwned` on an intermediate nested update — preventing overwrite leaks!), AND no
      OTHER field of `n` may be consumed (`∀ p, (n, p) ∈ st.consumed -> p = [.record idx]`)!
    - If field `idx` does NOT require a drop, `noConsumedFields st n` must hold!
    - Consumes `n` from `H` (`H1 = H.filter (· != n)`), consumes `v` via `HeapConsumeAtom` from `H1`
      into `H'`, and forbids post-move borrow aliasing of `v` against moved `n`! -/
def HeapRecordSetInPlace (prog : CoreProgram) (H : List String) (st : SlotState)
    (t : Atom) (mn : String) (idx : Nat) (v : Atom) (H' : List String) : Prop :=
  atomNotDeadSlot H st t ∧
  match t with
  | .var n ty =>
    ty = .record mn ∧ prog.needsDrop ty = true ∧ n ∈ H ∧
    (if recordFieldNeedsDrop prog mn idx then
       (n, [.record idx]) ∈ st.consumed ∧
       (∀ p, (n, p) ∈ st.consumed -> p = [.record idx])
     else
       noConsumedFields st n) ∧
    let H1 := H.filter (· != n)
    HeapConsumeAtom prog H1 st v H' ∧
    (prog.needsDrop v.ty = false -> provIsValid H' st (borrowProv H st v))
  | _ => False

/-- **Strict Exact-Once Provenance-Tracking Heap-Balance Judgment (`HeapBalanced`):**
    `HeapBalanced prog H_in S_in e H_out S_out P_out` holds iff along EVERY execution path of `e`
    starting from live owned handles `H_in` and tree-capability state `S_in`:
    1. Every move, multi-atom operation, `.dropVal`, `.takeOwned`, `.cloneVal`, `.borrowVal`,
       `.callClosure`, projection, `.ctorTag`, scrutinee/index read, and `.freeShallow` obeys
       exact-once ownership across root containers, nested field paths, AND compound/multi-origin/
       caller-mixed borrows (**zero double-free, zero alias double-free, zero parent/child/clone/
       borrow/proj/tag/call/return/multi-atom aliasing UAF, zero owned-or-borrow shadow double-free,
       zero owner-name resurrection, zero dropping borrow params / `.borrowVal` / joined /
       unknown-tainted / untyped-non-borrow-merged / phantom-origin borrows, zero whole-drop after
       partial field drop**),
    2. Every drop-requiring OR `.borrow` `letVal` binder satisfies `freshBinderForState H1 S1 name`,
    3. Every non-trapping exit path ends with exact live handle list `H_out`, exact lexical slot
       scope `S_out.slots = S_in.slots`, monotonic `S_out.consumed`, and tight normalized borrow
       provenance `P_out` (`SlotProv.bottom` exclusively on diverging paths; `P_out.origins = []`
       at function exit → **zero leaks and zero dangling local-borrow returns while still admitting
       caller-owned borrow returns!**). -/
inductive HeapBalanced (prog : CoreProgram) :
    List String -> SlotState -> CoreExpr -> List String -> SlotState -> SlotProv -> Prop where
  | atom {H H' S a} :
      HeapConsumeAtom prog H S a H' ->
      HeapBalanced prog H S (.atom a) H' S
        (if a.ty.isBorrow then normalizeProv (atomProv prog H S a)
         else carriedBorrowProv prog H S a.ty [a])
  | stringLit {H S s} :
      HeapBalanced prog H S (.stringLit s) H S SlotProv.opaque
  | unary {H H' S op arg ty} :
      HeapConsumeAtom prog H S arg H' ->
      HeapBalanced prog H S (.unary op arg ty) H' S SlotProv.opaque
  | binary {H H' S op l r ty} :
      HeapConsumeAtoms prog H S [l, r] H' ->
      HeapBalanced prog H S (.binary op l r ty) H' S
        (if ty.isBorrow then
          { origins := (borrowProv H S l).origins ++ (borrowProv H S r).origins, hasUnknown := true }
         else carriedBorrowProv prog H S ty [l, r])
  | callDirect {H H' S fn args ty} :
      HeapConsumeAtoms prog H S args H' ->
      HeapBalanced prog H S (.callDirect fn args ty) H' S
        (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv H S a).origins), hasUnknown := true }
         else carriedBorrowProv prog H S ty args)
  | callForeign {H H' S cSym args ty} :
      HeapConsumeAtoms prog H S args H' ->
      HeapBalanced prog H S (.callForeign cSym args ty) H' S
        (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv H S a).origins), hasUnknown := true }
         else carriedBorrowProv prog H S ty args)
  | primCall {H H' S op args ty} :
      HeapConsumeAtoms prog H S args H' ->
      HeapBalanced prog H S (.primCall op args ty) H' S
        (if ty.isBorrow then { origins := args.flatMap (fun a => (borrowProv H S a).origins), hasUnknown := true }
         else carriedBorrowProv prog H S ty args)
  | makeClosure {H H' S clo caps ty} :
      HeapConsumeAtoms prog H S caps H' ->
      HeapBalanced prog H S (.makeClosure clo caps ty) H' S
        (carriedBorrowProv prog H S ty caps)
  | callClosure {H H' S cal args ty} :
      HeapConsumeAtoms prog H S args H' ->
      HeapReadWholeAtom prog H' S cal ->
      provIsValid H' S (borrowProv H S cal) ->
      HeapBalanced prog H S (.callClosure cal args ty) H' S
        (if ty.isBorrow then
          { origins := (borrowProv H S cal).origins ++ args.flatMap (fun a => (borrowProv H S a).origins)
          , hasUnknown := true }
         else carriedBorrowProv prog H S ty (cal :: args))
  | makeTuple {H H' S elems ty} :
      HeapConsumeAtoms prog H S elems H' ->
      HeapBalanced prog H S (.makeTuple elems ty) H' S
        (carriedBorrowProv prog H S ty elems)
  | tupleProj {H S t idx ty} :
      HeapReadProjField prog H S t (.tuple idx) ->
      HeapBalanced prog H S (.tupleProj t idx ty) H S
        (if ty.isBorrow then normalizeProv (projProv prog H S t none (.tuple idx))
         else carriedBorrowProv prog H S ty [t])
  | makeRecord {H H' S mn fs ty} :
      HeapConsumeAtoms prog H S fs H' ->
      HeapBalanced prog H S (.makeRecord mn fs ty) H' S
        (carriedBorrowProv prog H S ty fs)
  | recordProj {H S t mn idx ty} :
      HeapReadProjField prog H S t (.record idx) ->
      HeapBalanced prog H S (.recordProj t mn idx ty) H S
        (if ty.isBorrow then normalizeProv (projProv prog H S t (some mn) (.record idx))
         else carriedBorrowProv prog H S ty [t])
  | recordSetInPlace {H H' S t mn idx v ty} :
      HeapRecordSetInPlace prog H S t mn idx v H' ->
      HeapBalanced prog H S (.recordSetInPlace t mn idx v ty) H' S
        (carriedBorrowProv prog H S ty [t, v])
  | makeCtor {H H' S mn tag fs ty} :
      HeapConsumeAtoms prog H S fs H' ->
      HeapBalanced prog H S (.makeCtor mn tag fs ty) H' S
        (carriedBorrowProv prog H S ty fs)
  | ctorTag {H S t mn} :
      HeapReadAtom prog H S t ->
      HeapBalanced prog H S (.ctorTag t mn) H S SlotProv.opaque
  | ctorProj {H S t mn tag idx ty} :
      HeapReadProjField prog H S t (.ctor tag idx) ->
      HeapBalanced prog H S (.ctorProj t mn tag idx ty) H S
        (if ty.isBorrow then normalizeProv (projProv prog H S t (some mn) (.ctor tag idx))
         else carriedBorrowProv prog H S ty [t])
  | makeArray {H H' S elems et} :
      HeapConsumeAtoms prog H S elems H' ->
      HeapBalanced prog H S (.makeArray elems et) H' S
        (carriedBorrowProv prog H S (.array et) elems)
  | arraySet {H H' S arr idx val et} :
      HeapConsumeAtoms prog H S [arr, val] H' ->
      HeapReadAtom prog H S idx ->
      provIsValid H' S (borrowProv H S idx) ->
      HeapBalanced prog H S (.arraySet arr idx val et) H' S
        (carriedBorrowProv prog H S (.array et) [arr, val])
  | arraySwap {H H' S arr i j et} :
      HeapConsumeAtom prog H S arr H' ->
      HeapReadAtom prog H S i ->
      HeapReadAtom prog H S j ->
      provIsValid H' S (borrowProv H S i) ->
      provIsValid H' S (borrowProv H S j) ->
      HeapBalanced prog H S (.arraySwap arr i j et) H' S
        (carriedBorrowProv prog H S (.array et) [arr])
  | borrowVal {H S t ty} :
      HeapReadWholeAtom prog H S t ->
      HeapBalanced prog H S (.borrowVal t ty) H S
        (if ty.isBorrow then borrowProv H S t else SlotProv.opaque)
  | takeOwned {H H' S S' t ty} :
      HeapConsumeSlotOrOwned H S t H' S' ->
      HeapBalanced prog H S (.takeOwned t ty) H' S'
        (carriedBorrowProv prog H S ty [t])
  | cloneVal {H S t ty} :
      HeapReadWholeAtom prog H S t ->
      HeapBalanced prog H S (.cloneVal t ty) H S
        (carriedBorrowProv prog H S ty [t])
  | dropVal {H H' S S' t ty} :
      HeapConsumeSlotOrOwned H S t H' S' ->
      HeapBalanced prog H S (.dropVal t ty) H' S' SlotProv.opaque
  | freeShallow {H H' S t} :
      HeapConsumeAtomUncond H t H' ->
      HeapBalanced prog H S (.freeShallow t) H' S SlotProv.opaque
  | trap {H H' S r ty} (C' : List (String × List FieldStep)) :
      HeapBalanced prog H S (.trap r ty) H' { slots := S.slots, consumed := C' } SlotProv.bottom
  | letVal {H H1 H2 S S1 S2 P1 P2 name ty rhs body} :
      HeapBalanced prog H S rhs H1 S1 P1 ->
      ((prog.needsDrop ty = true ∨ tyCanCarryBorrowCore prog ty = true) -> freshBinderForState H1 S1 name) ->
      (ty.isBorrow = true -> rhs.ty.isBorrow = true) ->
      HeapBalanced prog (if prog.needsDrop ty then name :: H1 else H1)
        (bindSlotProv prog S1 name ty P1) body H2 S2 P2 ->
      HeapBalanced prog H S (.letVal name ty rhs body) H2 (exitLetSlotState prog name ty S2) P2
  | caseBool {H H' S S1 S2 S' P1 P2 P' s onT onF ty} :
      HeapReadAtom prog H S s ->
      provIsValid H S (borrowProv H S s) ->
      HeapBalanced prog H S onT H' S1 P1 ->
      HeapBalanced prog H S onF H' S2 P2 ->
      slotStateValidJoin S S' S1 ->
      slotStateValidJoin S S' S2 ->
      (tyCanCarryBorrowCore prog ty = false -> P'.origins = []) ->
      (ty.isBorrow = false -> (∀ o p cc, (o, p, cc) ∈ P'.origins -> cc = false) ∧ (P'.origins ≠ [] -> P'.hasUnknown = true)) ->
      normalizeProv P' = P' ->
      provSub P1 P' ->
      provSub P2 P' ->
      (∀ o p cc, (o, p, cc) ∈ P'.origins ->
        (∃ c1, (o, p, c1) ∈ P1.origins) ∨ (∃ c2, (o, p, c2) ∈ P2.origins)) ->
      HeapBalanced prog H S (.caseBool s onT onF ty) H' S' P'
  | caseInt {H H' S Sdef S' Pdef P' s brs defBr ty}
      (brInfos : List (SlotState × SlotProv)) :
      HeapReadAtom prog H S s ->
      provIsValid H S (borrowProv H S s) ->
      brs.length = brInfos.length ->
      (∀ (i : Nat) (h1 : i < brs.length) (h2 : i < brInfos.length),
        HeapBalanced prog H S brs[i].2 H' brInfos[i].1 brInfos[i].2) ->
      (∀ (i : Nat) (_ : i < brs.length) (h2 : i < brInfos.length),
        slotStateValidJoin S S' brInfos[i].1 ∧ provSub brInfos[i].2 P') ->
      HeapBalanced prog H S defBr H' Sdef Pdef ->
      slotStateValidJoin S S' Sdef ->
      provSub Pdef P' ->
      (∀ o p cc, (o, p, cc) ∈ P'.origins ->
        (∃ sp ∈ brInfos, ∃ c1, (o, p, c1) ∈ sp.2.origins) ∨
        (∃ c2, (o, p, c2) ∈ Pdef.origins)) ->
      (tyCanCarryBorrowCore prog ty = false -> P'.origins = []) ->
      (ty.isBorrow = false -> (∀ o p cc, (o, p, cc) ∈ P'.origins -> cc = false) ∧ (P'.origins ≠ [] -> P'.hasUnknown = true)) ->
      normalizeProv P' = P' ->
      HeapBalanced prog H S (.caseInt s brs defBr ty) H' S' P'

private inductive PairwiseRel {α β : Type} (R : α -> β -> Prop) : List α -> List β -> Prop
  | nil : PairwiseRel R [] []
  | cons : R a b -> PairwiseRel R as bs -> PairwiseRel R (a :: as) (b :: bs)

private theorem pairwiseRel_to_indexed {α β : Type} {R : α -> β -> Prop} {xs : List α} {ys : List β}
    (h : PairwiseRel R xs ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i] := by
  induction h with
  | nil => exact ⟨rfl, fun _ h1 _ => by cases h1⟩
  | cons hr _ ih =>
    refine ⟨congrArg Nat.succ ih.1, fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hr
    | succ j => exact ih.2 j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem slotStateValidJoin_refl {S_in S : SlotState}
    (hEq : S.slots = S_in.slots) : slotStateValidJoin S_in S S :=
  ⟨hEq, hEq, fun _ h => h⟩

private theorem needsDrop_implies_not_borrow (prog : CoreProgram) (t : Ty)
    (h : prog.needsDrop t = true) : t.isBorrow = false := by
  cases t with
  | borrow _ =>
    unfold CoreProgram.needsDrop tyNeedsDrop tyNeedsDrop.go at h
    cases h
  | int | int32 | uint32 | uint64 | byte | float | float32 | vec2 | vec3 | vec4
  | bool | char | string | unit | console | file
  | array _ | slice _ | strSlice | box _ | arena _ | arenaId _ | slotMap _ | slotId _ | compactSlotMap _ | compactSlotId _ | secondaryMap _ _ | gcArena _ | gcId _
  | scope | sender _ | receiver _ | reply _ | awaiter _ | reqSender _ _ | reqReceiver _ _
  | tuple _ | adt _ | record _ | fn _ _ => rfl

private theorem list_filter_bind_cancel {α : Type} (p : α -> Bool) (xs ys : List α)
    (hXs : ∀ x ∈ xs, p x = false) (hYs : ∀ y ∈ ys, p y = true) :
    (xs ++ ys).filter p = ys := by
  rw [List.filter_append]
  have h1 : xs.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [hXs x hx]
  have h2 : ys.filter p = ys := List.filter_eq_self.mpr hYs
  rw [h1, h2, List.nil_append]

private theorem exitLetSlotState_cancel (prog : CoreProgram) (S1 S2 : SlotState) (name : String) (ty : Ty) (P1 : SlotProv)
    (hFresh : tyCanCarryBorrowCore prog ty = true -> ∀ c ∈ S1.slots, c.slotName ≠ name)
    (hSlots : S2.slots = (bindSlotProv prog S1 name ty P1).slots) :
    (exitLetSlotState prog name ty S2).slots = S1.slots := by
  unfold exitLetSlotState
  unfold bindSlotProv at hSlots
  cases hB : ty.isBorrow with
  | true =>
    have hCarry := tyCanCarryBorrowCore_of_isBorrow prog ty hB
    simp only [hB, Bool.true_or, ↓reduceIte] at hSlots ⊢
    rw [hSlots]
    apply list_filter_bind_cancel
    · intro c hc
      rcases List.mem_map.mp hc with ⟨⟨o, p, cc⟩, _, rfl⟩
      simp
    · intro c hc
      exact bne_iff_ne.mpr (hFresh hCarry c hc)
  | false =>
    cases hC : tyCanCarryBorrowCore prog ty with
    | false => simp [hB, hC] at hSlots ⊢; exact hSlots
    | true =>
      simp only [hB, hC, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hSlots ⊢
      rw [hSlots]
      apply list_filter_bind_cancel
      · intro c hc
        rcases List.mem_map.mp hc with ⟨⟨o, p, cc⟩, _, rfl⟩
        simp
      · intro c hc
        exact bne_iff_ne.mpr (hFresh hC c hc)

private theorem exitLetSlotState_bind_eq (prog : CoreProgram) (S : SlotState) (name : String) (ty : Ty) (P : SlotProv)
    (hFresh : tyCanCarryBorrowCore prog ty = true -> ∀ c ∈ S.slots, c.slotName ≠ name) :
    exitLetSlotState prog name ty (bindSlotProv prog S name ty P) = S := by
  cases S with
  | mk sl co =>
    have hSl := exitLetSlotState_cancel prog { slots := sl, consumed := co }
      (bindSlotProv prog { slots := sl, consumed := co } name ty P) name ty P hFresh rfl
    have hCo : (exitLetSlotState prog name ty (bindSlotProv prog { slots := sl, consumed := co } name ty P)).consumed = co := by
      unfold exitLetSlotState bindSlotProv
      cases ty.isBorrow <;> cases tyCanCarryBorrowCore prog ty <;> rfl
    cases hE : exitLetSlotState prog name ty (bindSlotProv prog { slots := sl, consumed := co } name ty P) with
    | mk sl' co' =>
      rw [hE] at hSl hCo; dsimp only at hSl hCo
      subst hSl; subst hCo; rfl

private theorem slotOrOwned_slots_eq {H H' : List String} {S S' : SlotState} {a : Atom}
    (hStep : HeapConsumeSlotOrOwned H S a H' S') : S'.slots = S.slots := by
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    rcases hStep with ⟨_, rfl⟩; rfl
  | var _ _ =>
    rcases hStep with ⟨_, _, _, _, rfl⟩ | ⟨_, _, ⟨_, _, _, _, _, _, _, rfl⟩⟩ <;> rfl

/-- Structural invariant: `HeapBalanced` ALWAYS preserves the lexical `slots` environment! -/
theorem heapBalanced_slots_eq {prog : CoreProgram} {H H' : List String} {S S' : SlotState}
    {e : CoreExpr} {P : SlotProv}
    (hHB : HeapBalanced prog H S e H' S' P) : S'.slots = S.slots := by
  induction hHB with
  | atom _ | stringLit | unary _ | binary _ | callDirect _ | callForeign _ | primCall _ | makeClosure _
  | callClosure _ _ _ | makeTuple _ | tupleProj _ | makeRecord _ | recordProj _
  | recordSetInPlace _ | makeCtor _ | ctorTag _ | ctorProj _ | makeArray _ | arraySet _ _ _
  | arraySwap _ _ _ _ _ | borrowVal _ | cloneVal _ | freeShallow _ | trap _ => rfl
  | takeOwned hStep | dropVal hStep => exact slotOrOwned_slots_eq hStep
  | letVal _ hFresh _ _ ihR ihB =>
    have hExit := exitLetSlotState_cancel prog _ _ _ _ _ (fun hC => fun c hc => (hFresh (Or.inr hC)).2.1 c hc |>.1) ihB
    rw [hExit, ihR]
  | caseBool _ _ _ _ hJ1 _ _ _ _ _ _ _ _ _ => exact hJ1.1
  | caseInt _ _ _ _ _ _ _ hJD _ _ _ _ _ _ => exact hJD.1

private theorem borrowProv_all_false (H : List String) (S : SlotState) (t : Atom) :
    ∀ o p cc, (o, p, cc) ∈ (borrowProv H S t).origins -> cc = false := by
  intro o p cc hm
  unfold borrowProv at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨⟨_, _, _⟩, _, heq⟩
    injection heq with _ hrest
    injection hrest with _ hcc
    exact hcc.symm
  · cases t with
    | var vn vt =>
      dsimp only at h2
      split at h2
      · rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
        injection heq with _ hrest
        injection hrest with _ hcc
        exact hcc.symm
      · cases h2
    | _ => cases h2

private theorem carriedBorrowProv_all_false (prog : CoreProgram) (H : List String) (S : SlotState)
    (resTy : Ty) (atoms : List Atom) :
    ∀ o p cc, (o, p, cc) ∈ (carriedBorrowProv prog H S resTy atoms).origins -> cc = false := by
  intro o p cc hm
  unfold carriedBorrowProv at hm
  split at hm
  · rcases List.mem_flatMap.mp hm with ⟨a, _, ha⟩
    unfold atomCarriedOrigins at ha
    split at ha
    · exact borrowProv_all_false H S a o p cc ha
    · cases a with
      | var _ _ =>
        rcases List.mem_map.mp ha with ⟨_, _, heq⟩
        injection heq with _ hrest
        injection hrest with _ hcc
        exact hcc.symm
      | _ => cases ha
  · cases hm

private theorem carriedBorrowProv_hasUnknown (prog : CoreProgram) (H : List String) (S : SlotState)
    (resTy : Ty) (atoms : List Atom) :
    (carriedBorrowProv prog H S resTy atoms).hasUnknown = true := by
  unfold carriedBorrowProv; split <;> rfl

/-- Structural invariant: any expression whose type cannot carry borrows/closures has `P.origins = []`! -/
theorem heapBalanced_prov_noncarry {prog : CoreProgram} {H H' : List String} {S S' : SlotState}
    {e : CoreExpr} {P : SlotProv}
    (hHB : HeapBalanced prog H S e H' S' P)
    (hNC : tyCanCarryBorrowCore prog e.ty = false) : P.origins = [] := by
  have hNB : e.ty.isBorrow = false := by
    cases h : e.ty.isBorrow with
    | false => rfl
    | true => rw [tyCanCarryBorrowCore_of_isBorrow prog e.ty h] at hNC; cases hNC
  induction hHB with
  | atom _ | binary _ | callDirect _ | callForeign _ | primCall _ | callClosure _ _ _ | tupleProj _ | recordProj _
  | ctorProj _ =>
    simp only [CoreExpr.ty] at hNC hNB
    simp only [hNB, Bool.false_eq_true, ↓reduceIte, carriedBorrowProv, hNC]; rfl
  | borrowVal _ =>
    simp only [CoreExpr.ty] at hNB
    simp only [hNB, Bool.false_eq_true, ↓reduceIte]; rfl
  | makeClosure _ | makeTuple _ | makeRecord _ | recordSetInPlace _ | makeCtor _
  | makeArray _ | arraySet _ _ _ | arraySwap _ _ _ _ _ | takeOwned _ | cloneVal _ =>
    simp only [CoreExpr.ty] at hNC
    simp only [carriedBorrowProv, hNC, Bool.false_eq_true, ↓reduceIte]; rfl
  | stringLit | unary _ | ctorTag _ | dropVal _ | freeShallow _ | trap _ => rfl
  | letVal _ _ _ _ _ ihB => exact ihB hNC hNB
  | caseBool _ _ _ _ _ _ hNCc _ _ _ _ _ _ _ => exact hNCc hNC
  | caseInt _ _ _ _ _ _ _ _ _ _ hNCc _ _ _ => exact hNCc hNC

/-- Structural invariant: every non-borrow expression outputs exclusively `canConsume = false` origins,
    and whenever `P.origins ≠ []` has `P.hasUnknown = true`! -/
theorem heapBalanced_prov_nonborrow {prog : CoreProgram} {H H' : List String} {S S' : SlotState}
    {e : CoreExpr} {P : SlotProv}
    (hHB : HeapBalanced prog H S e H' S' P)
    (hNB : e.ty.isBorrow = false) :
    (∀ o p cc, (o, p, cc) ∈ P.origins -> cc = false) ∧ (P.origins ≠ [] -> P.hasUnknown = true) := by
  induction hHB with
  | atom _ | binary _ | callDirect _ | callForeign _ | primCall _ | callClosure _ _ _ | tupleProj _ | recordProj _
  | ctorProj _ =>
    simp only [CoreExpr.ty] at hNB
    simp only [hNB, Bool.false_eq_true, ↓reduceIte]
    exact ⟨carriedBorrowProv_all_false _ _ _ _ _, fun _ => carriedBorrowProv_hasUnknown _ _ _ _ _⟩
  | makeClosure _ | makeTuple _ | makeRecord _ | recordSetInPlace _ | makeCtor _
  | makeArray _ | arraySet _ _ _ | arraySwap _ _ _ _ _ | takeOwned _ | cloneVal _ =>
    exact ⟨carriedBorrowProv_all_false _ _ _ _ _, fun _ => carriedBorrowProv_hasUnknown _ _ _ _ _⟩
  | borrowVal _ =>
    simp only [CoreExpr.ty] at hNB
    simp only [hNB, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun _ _ _ h => by cases h), (fun h => absurd rfl h)⟩
  | stringLit | unary _ | ctorTag _ | dropVal _ | freeShallow _ | trap _ =>
    exact ⟨(fun _ _ _ h => by cases h), (fun h => absurd rfl h)⟩
  | letVal _ _ _ _ _ ihB => exact ihB hNB
  | caseBool _ _ _ _ _ _ _ hNBc _ _ _ _ _ _ => exact hNBc hNB
  | caseInt _ _ _ _ _ _ _ _ _ _ _ hNBc _ _ => exact hNBc hNB

/-- Structural invariant: every `HeapBalanced` output provenance `P` is already normalized! -/
theorem heapBalanced_prov_norm {prog : CoreProgram} {H H' : List String} {S S' : SlotState}
    {e : CoreExpr} {P : SlotProv}
    (hHB : HeapBalanced prog H S e H' S' P) : normalizeProv P = P := by
  induction hHB with
  | atom _ | tupleProj _ | recordProj _ | ctorProj _ =>
    split
    · exact normalizeProv_idem _
    · exact normalizeProv_all_false _ (carriedBorrowProv_all_false _ _ _ _ _)
  | makeClosure _ | makeTuple _ | makeRecord _ | recordSetInPlace _ | makeCtor _
  | makeArray _ | arraySet _ _ _ | arraySwap _ _ _ _ _ | takeOwned _ | cloneVal _ =>
    exact normalizeProv_all_false _ (carriedBorrowProv_all_false _ _ _ _ _)
  | stringLit | unary _ | ctorTag _ | dropVal _ | freeShallow _ | trap _ => rfl
  | binary _ =>
    split
    · apply normalizeProv_all_false
      intro o p cc hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact borrowProv_all_false _ _ _ o p cc h1
      · exact borrowProv_all_false _ _ _ o p cc h2
    · exact normalizeProv_all_false _ (carriedBorrowProv_all_false _ _ _ _ _)
  | borrowVal _ =>
    split
    · exact normalizeProv_all_false _ (borrowProv_all_false _ _ _)
    · rfl
  | callDirect _ | callForeign _ | primCall _ =>
    split
    · apply normalizeProv_all_false
      intro o p cc hm
      rcases List.mem_flatMap.mp hm with ⟨a, _, ha⟩
      exact borrowProv_all_false _ _ a o p cc ha
    · exact normalizeProv_all_false _ (carriedBorrowProv_all_false _ _ _ _ _)
  | callClosure _ _ _ =>
    split
    · apply normalizeProv_all_false
      intro o p cc hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact borrowProv_all_false _ _ _ o p cc h1
      · rcases List.mem_flatMap.mp h2 with ⟨a, _, ha⟩
        exact borrowProv_all_false _ _ a o p cc ha
    · exact normalizeProv_all_false _ (carriedBorrowProv_all_false _ _ _ _ _)
  | letVal _ _ _ _ _ ihB => exact ihB
  | caseBool _ _ _ _ _ _ _ _ hNorm _ _ _ _ _ => exact hNorm
  | caseInt _ _ _ _ _ _ _ _ _ _ _ _ hNorm _ => exact hNorm

private theorem resolveSlotTargets_noRet (H : List String) (S : SlotState) (t : Atom)
    (hNoRetH : ∀ n ∈ H, notRetName n)
    (hNoRetS : noRetInState S) :
    ∀ o p cc, (o, p, cc) ∈ (resolveSlotTargets H S t).origins -> notRetName o := by
  intro o p cc hm
  cases t with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    simp [resolveSlotTargets] at hm
  | var vn vt =>
    unfold resolveSlotTargets at hm
    cases hC : H.contains vn with
    | true =>
      simp only [hC, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _, _⟩
      exact hNoRetH o (List.contains_iff_mem.mp hC)
    | false =>
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · cases hm
      · rcases List.mem_map.mp hm with ⟨c, hcF, heq⟩
        injection heq with ho _
        subst ho
        exact (hNoRetS.1 c (List.mem_filter.mp hcF).1).2

private theorem resolveSlotTargets_nonEmptyOrUnk (H : List String) (S : SlotState) (t : Atom) :
    (resolveSlotTargets H S t).origins ≠ [] ∨ (resolveSlotTargets H S t).hasUnknown = true := by
  cases t with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    exact Or.inr rfl
  | var vn vt =>
    unfold resolveSlotTargets
    by_cases hC : H.contains vn = true
    · simp only [hC, ite_true]
      left; intro h; cases h
    · simp only [hC]
      by_cases hE : (S.slots.filter (fun c => c.slotName == vn)).isEmpty = true
      · simp only [hE, ite_true]
        exact Or.inr rfl
      · simp only [hE]
        left
        intro hNil
        have hF : S.slots.filter (fun c => c.slotName == vn) = [] := List.map_eq_nil_iff.mp hNil
        rw [hF] at hE; exact hE rfl

private theorem atomProv_noRet (prog : CoreProgram) (H : List String) (S : SlotState) (a : Atom)
    (hNoRetH : ∀ n ∈ H, notRetName n)
    (hNoRetS : noRetInState S) :
    ∀ o p cc, (o, p, cc) ∈ (atomProv prog H S a).origins -> notRetName o := by
  intro o p cc hm
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    simp [atomProv, SlotProv.opaque] at hm
  | var vn vt =>
    unfold atomProv at hm
    split at hm
    · cases hm
    · split at hm
      · rename_i hC
        rcases List.mem_cons.mp hm with hHead | hExtra
        · injection hHead with ho _
          subst ho
          exact hNoRetH o (List.contains_iff_mem.mp hC)
        · unfold storedSlotsOf at hExtra
          rcases List.mem_map.mp hExtra with ⟨c, hcF, heq⟩
          injection heq with ho _
          subst ho
          exact (hNoRetS.1 c (List.mem_filter.mp hcF).1).2
      · dsimp only at hm
        split at hm
        · cases hm
        · rcases List.mem_map.mp hm with ⟨c, hcF, heq⟩
          injection heq with ho _
          subst ho
          exact (hNoRetS.1 c (List.mem_filter.mp hcF).1).2

private theorem atomProv_nonEmptyOrUnk (prog : CoreProgram) (H : List String) (S : SlotState) (a : Atom) :
    (atomProv prog H S a).origins ≠ [] ∨ (atomProv prog H S a).hasUnknown = true := by
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    exact Or.inr rfl
  | var vn vt =>
    unfold atomProv
    by_cases hND : prog.needsDrop vt = true
    · simp only [hND, ite_true]; exact Or.inr rfl
    · simp only [hND]
      by_cases hC : H.contains vn = true
      · simp only [hC, ite_true]; left; intro h; cases h
      · simp only [hC]
        by_cases hE : (S.slots.filter (fun c => c.slotName == vn)).isEmpty = true
        · simp only [hE, ite_true]; exact Or.inr rfl
        · simp only [hE]
          left
          intro hNil
          have hF : S.slots.filter (fun c => c.slotName == vn) = [] := List.map_eq_nil_iff.mp hNil
          rw [hF] at hE; exact hE rfl

private theorem noRetInState_bindSlotProv (prog : CoreProgram) (S : SlotState) (name : String) (ty : Ty) (P : SlotProv)
    (hNoRetName : notRetName name)
    (hNoRetS : noRetInState S)
    (hNoRetP : ∀ o p cc, (o, p, cc) ∈ P.origins -> notRetName o) :
    noRetInState (bindSlotProv prog S name ty P) := by
  unfold bindSlotProv
  split
  · refine ⟨?_, hNoRetS.2⟩
    intro c hc
    rcases List.mem_append.mp hc with hNew | hOld
    · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
      rcases mem_normalizeProv_iff.mp ⟨cc, hInN⟩ with ⟨cc0, hInP⟩
      exact ⟨hNoRetName, hNoRetP o p cc0 hInP⟩
    · exact hNoRetS.1 c hOld
  · split
    · refine ⟨?_, hNoRetS.2⟩
      intro c hc
      rcases List.mem_append.mp hc with hNew | hOld
      · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
        rcases mem_normalizeProv_iff.mp ⟨cc, hInN⟩ with ⟨cc0, hInP⟩
        exact ⟨hNoRetName, hNoRetP o p cc0 hInP⟩
      · exact hNoRetS.1 c hOld
    · exact hNoRetS

private theorem noRetInState_exitLetSlotState (prog : CoreProgram) (S : SlotState) (name : String) (ty : Ty)
    (hNoRetS : noRetInState S) :
    noRetInState (exitLetSlotState prog name ty S) := by
  unfold exitLetSlotState
  split
  · exact ⟨fun c hc => hNoRetS.1 c (List.mem_filter.mp hc).1, hNoRetS.2⟩
  · exact hNoRetS

private theorem noRetInState_slotOrOwned {H H' : List String} {S S' : SlotState} {a : Atom}
    (hNoRetS : noRetInState S)
    (hStep : HeapConsumeSlotOrOwned H S a H' S') :
    noRetInState S' := by
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    rcases hStep with ⟨_, rfl⟩; exact hNoRetS
  | var vn vt =>
    rcases hStep with ⟨_, _, _, _, rfl⟩ | ⟨_, _, ⟨c, hcIn, _, _, _, _, _, rfl⟩⟩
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
    (zero double-free!), leaving `H \ drops`, `S`, and `P_out` intact for `k`. -/
theorem heapBalanced_emitDropChain (prog : CoreProgram) (drops : LiveSet) (k : CoreExpr)
    (uid : Nat) (H H_out : List String) (S S_out : SlotState) (P_out : SlotProv)
    (hSub : ∀ n ∈ drops.map Prod.fst, n ∈ H)
    (hNodup : (drops.map Prod.fst).Nodup)
    (hDropsND : LiveAllNeedsDrop prog drops)
    (hDropsWhole : noConsumedIn drops S)
    (hK : HeapBalanced prog (H.filter (fun n => !(drops.any (·.1 == n)))) S k H_out S_out P_out) :
    HeapBalanced prog H S (emitDropChain drops k uid).1 H_out S_out P_out := by
  induction drops generalizing k uid H S S_out P_out with
  | nil =>
    simp only [emitDropChain, List.foldl_nil]
    simpa [List.any_nil, list_filter_true] using hK
  | cons p rest ih =>
    rcases p with ⟨dn, dt⟩
    unfold emitDropChain
    simp only [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases hNodup with ⟨hdNotRest, hRestNodup⟩
    apply ih (.letVal s!"_drp_{uid}" .unit (.dropVal (.var dn dt) dt) k) (uid + 1) H S S_out P_out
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
          ((H.filter (fun n => !(rest.any (·.1 == n)))).filter (· != dn)) S SlotProv.opaque :=
        .dropVal (Or.inl ⟨hDtNotBorrow, hDnStillIn, hDnWhole, rfl, rfl⟩)
      have hUnitNoDrop : prog.needsDrop .unit = false := rfl
      have hExitUnit : exitLetSlotState prog s!"_drp_{uid}" .unit S_out = S_out := rfl
      rw [← hExitUnit]
      refine .letVal hDropStep (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) ?_
      simp only [hUnitNoDrop, Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow,
        tyCanCarryBorrowCore, tyCanCarryBorrowCore.go]
      rw [filter_remove_one]
      exact hK

private theorem list_any_const_of_ne_nil {α : Type} {xs : List α} (b : Bool) (hNe : xs ≠ []) :
    xs.any (fun _ => b) = b := by
  cases xs with
  | nil => exact absurd rfl hNe
  | cons _ _ => cases b <;> simp

private theorem provIsValid_borrowProv_of_filter {H_in H_filt : List String} {S : SlotState} {a : Atom}
    (hSub : ∀ n ∈ H_filt, n ∈ H_in)
    (hPVIn : provIsValid H_in S (borrowProv H_in S a))
    (hNotDead : atomNotDeadSlot H_filt S a) :
    provIsValid H_filt S (borrowProv H_filt S a) := by
  intro o p cc hm
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
    simp [borrowProv, resolveSlotTargets] at hm
  | var vn vt =>
    unfold borrowProv at hm
    rcases List.mem_append.mp hm with hMain | hExtra
    · unfold resolveSlotTargets at hMain
      by_cases hFC : H_filt.contains vn = true
      · simp only [hFC, ite_true, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hMain
        rcases hMain with ⟨rfl, rfl, rfl⟩
        have hInC : H_in.contains o = true :=
          List.contains_iff_mem.mpr (hSub o (List.contains_iff_mem.mp hFC))
        have hInBP : (o, [], false) ∈ (borrowProv H_in S (.var o vt)).origins := by
          unfold borrowProv resolveSlotTargets
          simp only [hInC, ite_true, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
          exact Or.inl trivial
        have hValIn := hPVIn o [] false hInBP
        simp only [slotIsValid, Bool.and_eq_true] at hValIn ⊢
        exact ⟨hFC, hValIn.2⟩
      · simp only [hFC] at hMain
        by_cases hE : (S.slots.filter (fun c => c.slotName == vn)).isEmpty = true
        · simp only [hE, ite_true] at hMain; cases hMain
        · simp only [hE] at hMain
          rcases List.mem_map.mp hMain with ⟨⟨o', p', cc'⟩, hInM, hEq⟩
          injection hEq with ho hrest
          injection hrest with hp hcc
          subst ho; subst hp; subst hcc
          rcases List.mem_map.mp hInM with ⟨c, hcF, hEqC⟩
          have hcIn := (List.mem_filter.mp hcF).1
          have hcName : c.slotName = vn := beq_iff_eq.mp (List.mem_filter.mp hcF).2
          injection hEqC with ho' hrest'
          injection hrest' with hp' _
          subst ho'; subst hp'
          have hValC := hNotDead c hcIn hcName
          simpa [slotIsValid] using hValC
    · dsimp only at hExtra
      split at hExtra
      · unfold storedSlotsOf at hExtra
        rcases List.mem_map.mp hExtra with ⟨c, hcF, hEqC⟩
        have hcIn := (List.mem_filter.mp hcF).1
        have hcName : c.slotName = vn := beq_iff_eq.mp (List.mem_filter.mp hcF).2
        injection hEqC with ho hrest
        injection hrest with hp hcc
        subst ho; subst hp; subst hcc
        have hValC := hNotDead c hcIn hcName
        simpa [slotIsValid] using hValC
      · cases hExtra

private theorem heapBalanced_wrapDropsAtExit_nonAtom (prog : CoreProgram) (drops : LiveSet)
    (other : CoreExpr) (uid : Nat) (H_in H_mid : List String) (S_in S_mid : SlotState) (P_mid : SlotProv)
    (hExpr : HeapBalanced prog H_in S_in other H_mid S_mid P_mid)
    (hNoRetSmid : noRetInState S_mid)
    (hDropsSub : ∀ n ∈ drops.map Prod.fst, n ∈ H_mid)
    (hRevNodup : (drops.reverse.map Prod.fst).Nodup)
    (hRevND : LiveAllNeedsDrop prog drops.reverse)
    (hRevWhole : noConsumedIn drops.reverse S_mid)
    (hAnyRev : ∀ n, drops.reverse.any (·.1 == n) = drops.any (·.1 == n))
    (hFreshRet : s!"_ret_{uid}" ∉ H_mid)
    (hProvValid : provIsValid (H_mid.filter (fun n => !(drops.any (·.1 == n)))) S_mid P_mid)
    (hNonEmptyOrUnk : P_mid.origins ≠ [] ∨ P_mid.hasUnknown = true) :
    let resTy := other.ty
    let retName := s!"_ret_{uid}"
    HeapBalanced prog H_in S_in
      (.letVal retName resTy other (emitDropChain drops.reverse (.atom (.var retName resTy)) (uid + 1)).1)
      (H_mid.filter (fun n => !(drops.any (·.1 == n)))) S_mid P_mid := by
  intro resTy retName
  have hRetFreshState : freshBinderForState H_mid S_mid retName := by
    refine ⟨hFreshRet, ?_, ?_⟩
    · intro c hc
      have hnr := hNoRetSmid.1 c hc
      exact ⟨fun heq => hnr.1 ⟨uid, heq⟩, fun heq => hnr.2 ⟨uid, heq⟩⟩
    · intro cp hcp heq
      exact hNoRetSmid.2 cp hcp ⟨uid, heq⟩
  have hRetFreshSlots : tyCanCarryBorrowCore prog resTy = true -> ∀ c ∈ S_mid.slots, c.slotName ≠ retName :=
    fun _ c hc => (hRetFreshState.2.1 c hc).1
  have hExitCancel : exitLetSlotState prog retName resTy (bindSlotProv prog S_mid retName resTy P_mid) = S_mid :=
    exitLetSlotState_bind_eq prog S_mid retName resTy P_mid hRetFreshSlots
  rw [← hExitCancel]
  refine .letVal hExpr (fun _ => hRetFreshState) id ?_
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
  have hSretCons : (bindSlotProv prog S_mid retName resTy P_mid).consumed = S_mid.consumed := by
    unfold bindSlotProv
    split
    · rfl
    · split <;> rfl
  have hRevWholeRet : noConsumedIn drops.reverse (bindSlotProv prog S_mid retName resTy P_mid) := by
    intro n hn p hp; rw [hSretCons] at hp; exact hRevWhole n hn p hp
  have hProvNorm : normalizeProv P_mid = P_mid := heapBalanced_prov_norm hExpr
  have hFiltOldNil : S_mid.slots.filter (fun c => c.slotName == retName) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc heq
    exact (hRetFreshState.2.1 c hc).1 (beq_iff_eq.mp heq)
  let H_base := H_mid.filter (fun n => !(drops.any (·.1 == n)))
  let S_ret := bindSlotProv prog S_mid retName resTy P_mid
  have hRetNotBase : H_base.contains retName = false := by
    cases hC : H_base.contains retName with
    | false => rfl
    | true => exact absurd (List.mem_filter.mp (List.contains_iff_mem.mp hC)).1 hFreshRet
  cases hB : resTy.isBorrow with
  | true =>
    have hND : prog.needsDrop resTy = false := by
      cases h : prog.needsDrop resTy with
      | false => rfl
      | true => rw [needsDrop_implies_not_borrow prog resTy h] at hB; cases hB
    simp only [hND, Bool.false_eq_true, ↓reduceIte]
    have hSubMid : ∀ n ∈ drops.reverse.map Prod.fst, n ∈ H_mid := by
      intro n hn
      rw [List.map_reverse, List.mem_reverse] at hn
      exact hDropsSub n hn
    apply heapBalanced_emitDropChain prog drops.reverse (.atom (.var retName resTy))
      (uid + 1) H_mid _ S_ret S_ret P_mid hSubMid hRevNodup hRevND hRevWholeRet
    let H_after := H_mid.filter (fun n => !(drops.reverse.any (·.1 == n)))
    have hHafterEq : H_after = H_base := by
      dsimp only [H_after, H_base]; congr 1; funext n; rw [hAnyRev]
    have hRetNotAfter : H_after.contains retName = false := by rw [hHafterEq]; exact hRetNotBase
    have hFiltRet : S_ret.slots.filter (fun c => c.slotName == retName) =
        P_mid.origins.map fun (o, p, cc) =>
          ({ slotName := retName, rootOwner := o, path := p, canConsume := cc, hasUnknown := P_mid.hasUnknown } : SlotCap) := by
      dsimp only [S_ret]
      unfold bindSlotProv
      simp only [hB, ↓reduceIte, hProvNorm, List.filter_append]
      have h1 : (P_mid.origins.map fun (o, p, cc) =>
          ({ slotName := retName, rootOwner := o, path := p, canConsume := cc, hasUnknown := P_mid.hasUnknown } : SlotCap)).filter (fun c => c.slotName == retName) =
          P_mid.origins.map fun (o, p, cc) =>
          ({ slotName := retName, rootOwner := o, path := p, canConsume := cc, hasUnknown := P_mid.hasUnknown } : SlotCap) := by
        apply List.filter_eq_self.mpr
        intro c hc
        rcases List.mem_map.mp hc with ⟨⟨o, p, cc⟩, _, rfl⟩
        simp
      rw [h1, hFiltOldNil, List.append_nil]
    have hAtomProvRet : (if (Atom.var retName resTy).ty.isBorrow then
        normalizeProv (atomProv prog H_after S_ret (.var retName resTy))
        else carriedBorrowProv prog H_after S_ret resTy [.var retName resTy]) = P_mid := by
      simp only [Atom.ty, hB, ↓reduceIte, atomProv, hND, Bool.false_eq_true, hRetNotAfter, hFiltRet]
      cases hOs : P_mid.origins with
      | nil =>
        have hUnk : P_mid.hasUnknown = true := by
          rcases hNonEmptyOrUnk with hNe | hU
          · exact absurd hOs hNe
          · exact hU
        cases P_mid with
        | mk os unk =>
          dsimp only at hOs hUnk; subst hOs; subst hUnk
          rfl
      | cons x xs =>
        simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hMapBack : ((x :: xs).map fun (o, p, cc) =>
            ({ slotName := retName, rootOwner := o, path := p, canConsume := cc, hasUnknown := P_mid.hasUnknown } : SlotCap)).map
            (fun c => (c.rootOwner, c.path, c.canConsume)) = x :: xs := by
          rw [List.map_map]
          have hId : ((fun c : SlotCap => (c.rootOwner, c.path, c.canConsume)) ∘
              (fun (y : SlotOrigin) => ({ slotName := retName, rootOwner := y.1, path := y.2.1, canConsume := y.2.2, hasUnknown := P_mid.hasUnknown } : SlotCap))) = id := by
            funext ⟨o, p, cc⟩; rfl
          rw [hId, List.map_id]
        have hAnyUnk : (((x :: xs).map fun (o, p, cc) =>
            ({ slotName := retName, rootOwner := o, path := p, canConsume := cc, hasUnknown := P_mid.hasUnknown } : SlotCap)).any
            (fun c => c.hasUnknown)) = P_mid.hasUnknown := by
          rw [List.any_map]
          exact list_any_const_of_ne_nil P_mid.hasUnknown (List.cons_ne_nil x xs)
        simp only [List.map_cons] at hMapBack hAnyUnk
        rw [hMapBack, hAnyUnk]
        have hMk : ({ origins := x :: xs, hasUnknown := P_mid.hasUnknown } : SlotProv) = P_mid := by
          cases P_mid with | mk os unk => dsimp only at hOs ⊢; rw [hOs]
        rw [hMk, hProvNorm]
    change HeapBalanced prog H_after S_ret (.atom (.var retName resTy)) _ S_ret P_mid
    rw [← hAtomProvRet]
    apply HeapBalanced.atom
    have hNotDeadRet : atomNotDeadSlot H_after S_ret (.var retName resTy) := by
      intro c hc hEqName
      dsimp only [S_ret] at hc ⊢
      unfold bindSlotProv at hc
      simp only [hB, ↓reduceIte, hProvNorm] at hc
      rcases List.mem_append.mp hc with hNew | hOld
      · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
        have hVal := hProvValid o p cc hInN
        rw [hHafterEq]
        simpa [slotIsValid, S_ret, hSretCons, H_base] using hVal
      · exact absurd hEqName (hRetFreshState.2.1 c hOld).1
    refine ⟨hNotDeadRet, ?_, ?_⟩
    · intro o p cc hm
      unfold borrowProv at hm
      simp only [hRetNotAfter, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hm
      unfold resolveSlotTargets at hm
      simp only [hRetNotAfter, Bool.false_eq_true, ↓reduceIte, hFiltRet] at hm
      split at hm
      · simp at hm
      · rcases List.mem_map.mp hm with ⟨⟨o', p', cc'⟩, hInM, hEq⟩
        injection hEq with ho hrest
        injection hrest with hp hcc
        subst ho; subst hp; subst hcc
        rcases List.mem_map.mp hInM with ⟨c, hcIn, hEqC⟩
        rcases List.mem_map.mp hcIn with ⟨⟨o0, p0, cc0⟩, hInP, rfl⟩
        injection hEqC with ho0 hrest0
        injection hrest0 with hp0 _
        subst ho0; subst hp0
        have hVal := hProvValid o0 p0 cc0 hInP
        rw [hHafterEq]
        simpa [slotIsValid, S_ret, hSretCons, H_base] using hVal
    · simp only [hND, Bool.false_eq_true, ↓reduceIte, hHafterEq]; rfl
  | false =>
    have hNBProps := heapBalanced_prov_nonborrow hExpr hB
    have hPUnk : P_mid.hasUnknown = true := by
      rcases hNonEmptyOrUnk with hNe | hU
      · exact hNBProps.2 hNe
      · exact hU
    have hAtomProvNB : ∀ Hx,
        (if (Atom.var retName resTy).ty.isBorrow then
           normalizeProv (atomProv prog Hx S_ret (.var retName resTy))
         else carriedBorrowProv prog Hx S_ret resTy [.var retName resTy]) = P_mid := by
      intro Hx
      simp only [Atom.ty, hB, Bool.false_eq_true, ↓reduceIte, carriedBorrowProv]
      cases hCarry : tyCanCarryBorrowCore prog resTy with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hPOs := heapBalanced_prov_noncarry hExpr hCarry
        cases P_mid with | mk os unk => dsimp only at hPOs hPUnk; subst hPOs; subst hPUnk; rfl
      | true =>
        simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                   atomCarriedOrigins, Atom.ty, hB, Bool.false_eq_true, storedSlotsOf]
        have hFiltRetC : S_ret.slots.filter (fun c => c.slotName == retName) =
            P_mid.origins.map fun (o, p, _) =>
              ({ slotName := retName, rootOwner := o, path := p, canConsume := false, hasUnknown := true } : SlotCap) := by
          dsimp only [S_ret]; unfold bindSlotProv
          simp only [hB, hCarry, Bool.false_eq_true, ↓reduceIte, hProvNorm, List.filter_append]
          have h1 : (P_mid.origins.map fun (o, p, _) =>
              ({ slotName := retName, rootOwner := o, path := p, canConsume := false, hasUnknown := true } : SlotCap)).filter (fun c => c.slotName == retName) =
              P_mid.origins.map fun (o, p, _) =>
              ({ slotName := retName, rootOwner := o, path := p, canConsume := false, hasUnknown := true } : SlotCap) := by
            apply List.filter_eq_self.mpr
            intro c hc; rcases List.mem_map.mp hc with ⟨⟨o, p, _⟩, _, rfl⟩; simp
          rw [h1, hFiltOldNil, List.append_nil]
        rw [hFiltRetC, List.map_map]
        have hMapEq : P_mid.origins.map
            ((fun c : SlotCap => (c.rootOwner, c.path, false)) ∘
              fun (y : SlotOrigin) => ({ slotName := retName, rootOwner := y.1, path := y.2.1, canConsume := false, hasUnknown := true } : SlotCap)) =
            P_mid.origins := by
          have hGen : ∀ (xs : List SlotOrigin), (∀ o p cc, (o, p, cc) ∈ xs -> cc = false) ->
              xs.map (fun y => (y.1, y.2.1, false)) = xs := by
            intro xs hF
            induction xs with
            | nil => rfl
            | cons hd tl ih =>
              rcases hd with ⟨o, p, cc⟩
              have hcc := hF o p cc (List.Mem.head _)
              subst hcc
              simp only [List.map_cons, ih (fun o' p' cc' hm => hF o' p' cc' (List.Mem.tail _ hm))]
          exact hGen P_mid.origins hNBProps.1
        rw [hMapEq]
        cases P_mid with | mk os unk => dsimp only at hPUnk ⊢; rw [hPUnk]
    have hNotDeadOfSup : ∀ Hx, (∀ n, H_base.contains n = true -> Hx.contains n = true) ->
        atomNotDeadSlot Hx S_ret (.var retName resTy) := by
      intro Hx hSup c hc hEqName
      dsimp only [S_ret] at hc ⊢
      unfold bindSlotProv at hc
      simp only [hB, Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · rcases List.mem_append.mp hc with hNew | hOld
        · rcases List.mem_map.mp hNew with ⟨⟨o, p, cc⟩, hInN, rfl⟩
          rw [hProvNorm] at hInN
          have hVal := hProvValid o p cc hInN
          simp only [slotIsValid, Bool.and_eq_true] at hVal ⊢
          exact ⟨hSup o hVal.1, by simpa [S_ret, hSretCons] using hVal.2⟩
        · exact absurd hEqName (hRetFreshState.2.1 c hOld).1
      · exact absurd hEqName (hRetFreshState.2.1 c hc).1
    cases hND : prog.needsDrop resTy with
    | true =>
      simp only [↓reduceIte]
      have hSubCons : ∀ n ∈ drops.reverse.map Prod.fst, n ∈ retName :: H_mid := by
        intro n hn
        rw [List.map_reverse, List.mem_reverse] at hn
        exact List.Mem.tail _ (hDropsSub n hn)
      apply heapBalanced_emitDropChain prog drops.reverse (.atom (.var retName resTy))
        (uid + 1) (retName :: H_mid) _ S_ret S_ret P_mid hSubCons hRevNodup hRevND hRevWholeRet
      let H_after := (retName :: H_mid).filter (fun n => !(drops.reverse.any (·.1 == n)))
      have hHafterCons : H_after = retName :: H_base := by
        dsimp only [H_after, H_base]
        simp only [List.filter_cons, hRetAnyFalse, Bool.not_false, ↓reduceIte]
        congr 2; funext n; rw [hAnyRev]
      have hHeadIn : H_after.contains retName = true := by
        rw [hHafterCons]; simp
      have hNotDead : atomNotDeadSlot H_after S_ret (.var retName resTy) :=
        hNotDeadOfSup H_after (fun n hn => by rw [hHafterCons]; simp [List.contains_iff_mem.mp hn])
      change HeapBalanced prog H_after S_ret (.atom (.var retName resTy)) _ S_ret P_mid
      rw [← hAtomProvNB H_after]
      apply HeapBalanced.atom
      refine ⟨hNotDead, ?_, ?_⟩
      · intro o p cc hm
        unfold borrowProv at hm
        rcases List.mem_append.mp hm with hMain | hExtra
        · unfold resolveSlotTargets at hMain
          simp only [hHeadIn, ite_true, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hMain
          rcases hMain with ⟨rfl, rfl, rfl⟩
          simp only [slotIsValid, hHeadIn, Bool.true_and, Bool.not_eq_true']
          cases hAny : S_ret.consumed.any (fun (o', cp) => o' == retName && pathsOverlap cp []) with
          | false => rfl
          | true =>
            rcases List.any_eq_true.mp hAny with ⟨⟨o', cp⟩, hcpIn, hCond⟩
            have hoEq : o' = retName := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hCond).1
            subst hoEq
            rw [hSretCons] at hcpIn
            exact absurd hcpIn (hRetWhole cp)
        · simp only [hHeadIn, ↓reduceIte, storedSlotsOf] at hExtra
          rcases List.mem_map.mp hExtra with ⟨c, hcF, hEqC⟩
          injection hEqC with ho hrest; injection hrest with hp hcc
          subst ho; subst hp; subst hcc
          have hVal := hNotDead c (List.mem_filter.mp hcF).1 (beq_iff_eq.mp (List.mem_filter.mp hcF).2)
          simpa [slotIsValid] using hVal
      · simp only [hND, ↓reduceIte, hHafterCons]
        refine ⟨List.Mem.head _, (fun p hp => by rw [hSretCons] at hp; exact hRetWhole p hp), ?_⟩
        have hRetNotMid : retName ∉ H_base := fun hm => hFreshRet (List.mem_filter.mp hm).1
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact (list_filter_not_mem hRetNotMid).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSubMid : ∀ n ∈ drops.reverse.map Prod.fst, n ∈ H_mid := by
        intro n hn
        rw [List.map_reverse, List.mem_reverse] at hn
        exact hDropsSub n hn
      apply heapBalanced_emitDropChain prog drops.reverse (.atom (.var retName resTy))
        (uid + 1) H_mid _ S_ret S_ret P_mid hSubMid hRevNodup hRevND hRevWholeRet
      let H_after := H_mid.filter (fun n => !(drops.reverse.any (·.1 == n)))
      have hHafterEq : H_after = H_base := by
        dsimp only [H_after, H_base]; congr 1; funext n; rw [hAnyRev]
      have hRetNotAfter : H_after.contains retName = false := by rw [hHafterEq]; exact hRetNotBase
      have hNotDead : atomNotDeadSlot H_after S_ret (.var retName resTy) :=
        hNotDeadOfSup H_after (fun _ hn => by rw [hHafterEq]; exact hn)
      change HeapBalanced prog H_after S_ret (.atom (.var retName resTy)) _ S_ret P_mid
      rw [← hAtomProvNB H_after]
      apply HeapBalanced.atom
      refine ⟨hNotDead, ?_, ?_⟩
      · intro o p cc hm
        unfold borrowProv at hm
        simp only [hRetNotAfter, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hm
        unfold resolveSlotTargets at hm
        simp only [hRetNotAfter, Bool.false_eq_true, ↓reduceIte] at hm
        split at hm
        · cases hm
        · rcases List.mem_map.mp hm with ⟨⟨o', p', cc'⟩, hInM, hEq⟩
          injection hEq with ho hrest; injection hrest with hp hcc
          subst ho; subst hp; subst hcc
          rcases List.mem_map.mp hInM with ⟨c, hcF, hEqC⟩
          injection hEqC with ho0 hrest0; injection hrest0 with hp0 _
          subst ho0; subst hp0
          have hVal := hNotDead c (List.mem_filter.mp hcF).1 (beq_iff_eq.mp (List.mem_filter.mp hcF).2)
          simpa [slotIsValid] using hVal
      · simp only [hND, Bool.false_eq_true, ↓reduceIte, hHafterEq]; rfl

/-- Wrapping `expr` with `wrapDropsAtExit drops expr uid` drops every handle in `drops` once
    (requiring every dropped handle to be live, distinct, non-borrow, and free of consumed child
    fields, AND forbidding ANY returned borrow — atom OR non-atom! — from pointing into any
    dropped handle via `provIsValid`) and preserves `H_mid \ drops`, `S_mid`, and `P_mid` verbatim! -/
theorem heapBalanced_wrapDropsAtExit (prog : CoreProgram) (drops : LiveSet) (expr : CoreExpr)
    (uid : Nat) (H_in H_mid : List String) (S_in S_mid : SlotState) (P_mid : SlotProv)
    (hNoRetSmid : noRetInState S_mid)
    (hExpr : HeapBalanced prog H_in S_in expr H_mid S_mid P_mid)
    (hDropsSub : ∀ n ∈ drops.map Prod.fst, n ∈ H_mid)
    (hDropsNodup : (drops.map Prod.fst).Nodup)
    (hDropsND : LiveAllNeedsDrop prog drops)
    (hDropsWhole : noConsumedIn drops S_mid)
    (hFreshRet : s!"_ret_{uid}" ∉ H_mid)
    (hProvValid : provIsValid (H_mid.filter (fun n => !(drops.any (·.1 == n)))) S_mid P_mid)
    (hNonEmptyOrUnk : P_mid.origins ≠ [] ∨ P_mid.hasUnknown = true)
    (hAtomDisj : ∀ a, expr = .atom a ->
      atomNotDeadSlot (H_in.filter (fun n => !(drops.any (·.1 == n)))) S_in a ∧
      match a with
      | .var n t => prog.needsDrop t = true -> n ∉ drops.map Prod.fst
      | _ => True) :
    HeapBalanced prog H_in S_in (wrapDropsAtExit drops expr uid).1
      (H_mid.filter (fun n => !(drops.any (·.1 == n)))) S_mid P_mid := by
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
          | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
            rw [← hCons.2.2]; exact hnMid
          | var vn vt =>
            have hC2 := hCons.2.2
            cases hND : prog.needsDrop vt with
            | true =>
              simp only [hND, ↓reduceIte] at hC2
              rcases hC2 with ⟨_, _, rfl⟩
              exact (List.mem_filter.mp hnMid).1
            | false =>
              simp only [hND, Bool.false_eq_true, ↓reduceIte] at hC2
              rw [← hC2]; exact hnMid
        apply heapBalanced_emitDropChain prog drops.reverse (.atom a) uid H_in _ S_in S_in _
          hSubIn hRevNodup hRevND hRevWhole
        have hProvEq : (if a.ty.isBorrow then normalizeProv (atomProv prog (H_in.filter (fun n => !(drops.reverse.any (·.1 == n)))) S_in a)
              else carriedBorrowProv prog (H_in.filter (fun n => !(drops.reverse.any (·.1 == n)))) S_in a.ty [a]) =
            (if a.ty.isBorrow then normalizeProv (atomProv prog H_in S_in a)
              else carriedBorrowProv prog H_in S_in a.ty [a]) := by
          cases hB : a.ty.isBorrow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, carriedBorrowProv, List.flatMap_cons,
                       List.flatMap_nil, List.append_nil, atomCarriedOrigins, hB]
          | true =>
            simp only [↓reduceIte]
            congr 1
            cases a with
            | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => rfl
            | var vn vt =>
              have hND : prog.needsDrop vt = false := by
                cases h : prog.needsDrop vt with
                | false => rfl
                | true =>
                  have hNB := needsDrop_implies_not_borrow prog vt h
                  simp [Atom.ty] at hB
                  rw [hNB] at hB; cases hB
              have hMidEqIn : H_mid = H_in := by
                have hC2 := hCons.2.2; simp only [hND, Bool.false_eq_true, ↓reduceIte] at hC2; exact hC2
              unfold atomProv
              simp only [hND, Bool.false_eq_true, ↓reduceIte]
              cases hInC : H_in.contains vn with
              | true =>
                have hInP : (vn, [], false) ∈ (if (Atom.var vn vt).ty.isBorrow then
                    normalizeProv (atomProv prog H_in S_in (.var vn vt))
                    else carriedBorrowProv prog H_in S_in (Atom.var vn vt).ty [.var vn vt]).origins := by
                  simp only [hB, ↓reduceIte, atomProv, hND, Bool.false_eq_true, hInC]
                  unfold normalizeProv
                  split
                  · exact List.Mem.head _
                  · exact List.Mem.head _
                have hVal := hProvValid vn [] false hInP
                simp only [slotIsValid, Bool.and_eq_true, hMidEqIn] at hVal
                have hFiltC : (H_in.filter (fun n => !(drops.reverse.any (·.1 == n)))).contains vn = true := by
                  have hEq : H_in.filter (fun n => !(drops.reverse.any (·.1 == n))) =
                      H_in.filter (fun n => !(drops.any (·.1 == n))) := by
                    congr 1; funext n; rw [hAnyRev]
                  rw [hEq]; exact hVal.1
                simp only [hFiltC, ↓reduceIte]
              | false =>
                have hFiltC : (H_in.filter (fun n => !(drops.reverse.any (·.1 == n)))).contains vn = false := by
                  cases hfc : (H_in.filter (fun n => !(drops.reverse.any (·.1 == n)))).contains vn with
                  | false => rfl
                  | true =>
                    have hm : vn ∈ H_in := (List.mem_filter.mp (List.contains_iff_mem.mp hfc)).1
                    have hc : H_in.contains vn = true := List.contains_iff_mem.mpr hm
                    rw [hInC] at hc; cases hc
                simp only [hFiltC, Bool.false_eq_true, ↓reduceIte]
        rw [← hProvEq]
        apply HeapBalanced.atom
        have hAD := hAtomDisj a rfl
        have hNotDeadFilt : atomNotDeadSlot (H_in.filter (fun n => !(drops.reverse.any (·.1 == n)))) S_in a := by
          simpa [hAnyRev] using hAD.1
        refine ⟨hNotDeadFilt, ?_, ?_⟩
        · exact provIsValid_borrowProv_of_filter (fun n hn => (List.mem_filter.mp hn).1) hCons.2.1 hNotDeadFilt
        · cases a with
          | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit =>
            have hC2 := hCons.2.2; subst hC2; simp only [hAnyRev]
          | var vn vt =>
            have hC2 := hCons.2.2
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
    | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
    | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
    | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _
    | letVal _ _ _ _ | caseBool _ _ _ _ | caseInt _ _ _ _ | trap _ _ =>
      exact heapBalanced_wrapDropsAtExit_nonAtom prog drops _ uid H_in H_mid S_in S_mid P_mid
        hExpr hNoRetSmid hDropsSub hRevNodup hRevND hRevWhole hAnyRev hFreshRet hProvValid hNonEmptyOrUnk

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

/-- Helper: every non-diverging `insertDropsExpr` preserves the expression's `.ty` verbatim! -/
theorem insertDropsExpr_ty_eq (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (uid : Nat) (e : CoreExpr)
    (hDepth : exprDepth e ≤ fuel)
    (hNoDiv : (insertDropsExpr fuel prog liveIn uid e).2.2.1 = false) :
    (insertDropsExpr fuel prog liveIn uid e).1.ty = e.ty := by
  induction fuel generalizing liveIn uid e with
  | zero => cases e <;> simp [exprDepth] at hDepth
  | succ f' ih =>
    cases e with
    | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _
    | callForeign _ _ _ | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _
    | tupleProj _ _ _ | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _
    | makeCtor _ _ _ _ | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _
    | arraySet _ _ _ _ | arraySwap _ _ _ _ | borrowVal _ _ | takeOwned _ _
    | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
      unfold insertDropsExpr; rfl
    | letVal name ty rhs body =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthB : exprDepth body ≤ f' := by split at hDepth <;> omega
      unfold insertDropsExpr at hNoDiv ⊢; dsimp only at hNoDiv ⊢
      cases hR : insertDropsExpr f' prog liveIn uid rhs with
      | mk r' restR =>
        rcases restR with ⟨lR, dR, u1⟩
        rw [hR] at hNoDiv; dsimp only at hNoDiv ⊢
        cases dR with
        | true => simp at hNoDiv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hNoDiv ⊢
          let lBodyIn := if prog.needsDrop ty then (name, ty) :: lR else lR
          have hB := ih lBodyIn u1 body hDepthB
          cases hBRes : insertDropsExpr f' prog lBodyIn u1 body with
          | mk b' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            rw [hBRes] at hNoDiv hB; dsimp only at hNoDiv hB ⊢
            cases dB with
            | true => simp at hNoDiv
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, CoreExpr.ty]
              split
              · rw [wrapDropsAtExit_ty]; exact hB rfl
              · exact hB rfl
    | caseBool _ _ _ _ =>
      unfold insertDropsExpr; dsimp only
      cases insertDropsExpr f' prog liveIn uid _ with
      | mk t' restT =>
        rcases restT with ⟨lT, dT, u1⟩
        cases insertDropsExpr f' prog liveIn u1 _ with
        | mk f'' restF =>
          rcases restF with ⟨lF, dF, u2⟩
          cases dT <;> cases dF <;> rfl
    | caseInt _ _ _ _ =>
      unfold insertDropsExpr; dsimp only
      cases insertDropsBranches f' prog liveIn uid _ with
      | mk proc u1 =>
        cases insertDropsExpr f' prog liveIn u1 _ with
        | mk def' restDef =>
          rcases restDef with ⟨lDef, dDef, u2⟩
          split <;> rfl

/-- True iff no provenance origin in `P.origins` references an internal `_ret_*` owner name. -/
def noRetInProv (P : SlotProv) : Prop :=
  ∀ o p cc, (o, p, cc) ∈ P.origins -> notRetName o

/-! Static affine validity of an input `CoreExpr` before drop insertion (established by
    `Ownership.lean` + `Lower.lean` fresh naming): every consumed owned atom is live with zero
    partially-consumed child fields, every tracked borrow read/consume/return is non-dead, every
    drop-requiring or `.borrow` `letVal` binder satisfies `freshBinderForState`, no `_ret_*` name
    is live, and no container dropped implicitly at exit has partially-consumed child fields or
    ANY returned borrow (atom OR non-atom!) pointing into it. -/
mutual
  def AffineValidBranches (prog : CoreProgram) (liveIn : LiveSet) (S : SlotState)
      (S_out : SlotState) (P_out : SlotProv) :
      List (Int × CoreExpr) -> List (SlotState × SlotProv) -> Prop
    | [], [] => True
    | (_, br) :: rest, (Sbr, Pbr) :: restInfos =>
      (AffineValid prog liveIn S br Sbr Pbr ∧
        slotStateValidJoin S S_out Sbr ∧ provSub Pbr P_out ∧
        ∀ fuel uid, exprDepth br ≤ fuel ->
          let r := insertDropsExpr fuel prog liveIn uid br
          (r.2.2.1 = true -> Pbr.origins = []) ∧
          (r.2.2.1 = false ->
            noConsumedIn r.2.1 Sbr ∧
            (∀ extra : LiveSet,
              (∀ n ∈ extra.map Prod.fst, n ∈ r.2.1.map Prod.fst) ->
              provIsValid ((r.2.1.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) Sbr Pbr) ∧
            ∀ a, r.1 = .atom a -> ∀ extra : LiveSet,
              (∀ n ∈ extra.map Prod.fst, n ∈ r.2.1.map Prod.fst) ->
              atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a)) ∧
      AffineValidBranches prog liveIn S S_out P_out rest restInfos
    | _, _ => False

  def AffineValid (prog : CoreProgram) (liveIn : LiveSet) (S : SlotState) :
      CoreExpr -> SlotState -> SlotProv -> Prop
    | .atom a, S_out, P_out =>
      HeapConsumeAtom prog (liveIn.map Prod.fst) S a ((consumeAtom prog liveIn a).map Prod.fst) ∧
      S_out = S ∧
      P_out = (if a.ty.isBorrow then normalizeProv (atomProv prog (liveIn.map Prod.fst) S a)
               else carriedBorrowProv prog (liveIn.map Prod.fst) S a.ty [a]) ∧
      match a with
      | .var n t => n ∈ liveIn.map Prod.fst -> prog.needsDrop t = true
      | _ => True
    | .stringLit _, S_out, P_out => S_out = S ∧ P_out = SlotProv.opaque
    | .trap _ _, _, _ => True
    | .tupleProj t idx ty, S_out, P_out =>
      HeapReadProjField prog (liveIn.map Prod.fst) S t (.tuple idx) ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then normalizeProv (projProv prog (liveIn.map Prod.fst) S t none (.tuple idx))
               else carriedBorrowProv prog (liveIn.map Prod.fst) S ty [t])
    | .recordProj t mn idx ty, S_out, P_out =>
      HeapReadProjField prog (liveIn.map Prod.fst) S t (.record idx) ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then normalizeProv (projProv prog (liveIn.map Prod.fst) S t (some mn) (.record idx))
               else carriedBorrowProv prog (liveIn.map Prod.fst) S ty [t])
    | .ctorProj t mn tag idx ty, S_out, P_out =>
      HeapReadProjField prog (liveIn.map Prod.fst) S t (.ctor tag idx) ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then normalizeProv (projProv prog (liveIn.map Prod.fst) S t (some mn) (.ctor tag idx))
               else carriedBorrowProv prog (liveIn.map Prod.fst) S ty [t])
    | .ctorTag t _, S_out, P_out =>
      HeapReadAtom prog (liveIn.map Prod.fst) S t ∧ S_out = S ∧ P_out = SlotProv.opaque
    | .borrowVal t ty, S_out, P_out =>
      HeapReadWholeAtom prog (liveIn.map Prod.fst) S t ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then borrowProv (liveIn.map Prod.fst) S t else SlotProv.opaque)
    | .cloneVal t ty, S_out, P_out =>
      HeapReadWholeAtom prog (liveIn.map Prod.fst) S t ∧ S_out = S ∧
      P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S ty [t]
    | .unary _ arg _, S_out, P_out =>
      HeapConsumeAtom prog (liveIn.map Prod.fst) S arg ((consumeAtom prog liveIn arg).map Prod.fst) ∧
      S_out = S ∧ P_out = SlotProv.opaque
    | .binary _ l r ty, S_out, P_out =>
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S [l, r] ((consumeAtoms prog liveIn [l, r]).map Prod.fst) ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then
        { origins := (borrowProv (liveIn.map Prod.fst) S l).origins ++ (borrowProv (liveIn.map Prod.fst) S r).origins
        , hasUnknown := true }
       else carriedBorrowProv prog (liveIn.map Prod.fst) S ty [l, r])
    | .callClosure cal args ty, S_out, P_out =>
      let l1 := consumeAtoms prog liveIn args
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S args (l1.map Prod.fst) ∧
      HeapReadWholeAtom prog (l1.map Prod.fst) S cal ∧
      provIsValid (l1.map Prod.fst) S (borrowProv (liveIn.map Prod.fst) S cal) ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then
        { origins := (borrowProv (liveIn.map Prod.fst) S cal).origins ++
                     args.flatMap (fun a => (borrowProv (liveIn.map Prod.fst) S a).origins)
        , hasUnknown := true }
       else carriedBorrowProv prog (liveIn.map Prod.fst) S ty (cal :: args))
    | .callDirect _ args ty, S_out, P_out | .callForeign _ args ty, S_out, P_out | .primCall _ args ty, S_out, P_out =>
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S args ((consumeAtoms prog liveIn args).map Prod.fst) ∧
      S_out = S ∧
      P_out = (if ty.isBorrow then
        { origins := args.flatMap (fun a => (borrowProv (liveIn.map Prod.fst) S a).origins)
        , hasUnknown := true }
       else carriedBorrowProv prog (liveIn.map Prod.fst) S ty args)
    | .makeClosure _ args ty, S_out, P_out
    | .makeTuple args ty, S_out, P_out | .makeRecord _ args ty, S_out, P_out | .makeCtor _ _ args ty, S_out, P_out =>
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S args ((consumeAtoms prog liveIn args).map Prod.fst) ∧
      S_out = S ∧ P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S ty args
    | .makeArray args et, S_out, P_out =>
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S args ((consumeAtoms prog liveIn args).map Prod.fst) ∧
      S_out = S ∧ P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S (.array et) args
    | .recordSetInPlace t mn idx v ty, S_out, P_out =>
      HeapRecordSetInPlace prog (liveIn.map Prod.fst) S t mn idx v ((consumeAtoms prog liveIn [t, v]).map Prod.fst) ∧
      S_out = S ∧ P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S ty [t, v]
    | .arraySet arr idx val et, S_out, P_out =>
      let l2 := consumeAtoms prog liveIn [arr, val]
      HeapConsumeAtoms prog (liveIn.map Prod.fst) S [arr, val] (l2.map Prod.fst) ∧
      HeapReadAtom prog (liveIn.map Prod.fst) S idx ∧
      provIsValid (l2.map Prod.fst) S (borrowProv (liveIn.map Prod.fst) S idx) ∧
      S_out = S ∧ P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S (.array et) [arr, val]
    | .arraySwap arr i j et, S_out, P_out =>
      let l1 := consumeAtom prog liveIn arr
      HeapConsumeAtom prog (liveIn.map Prod.fst) S arr (l1.map Prod.fst) ∧
      HeapReadAtom prog (liveIn.map Prod.fst) S i ∧
      HeapReadAtom prog (liveIn.map Prod.fst) S j ∧
      provIsValid (l1.map Prod.fst) S (borrowProv (liveIn.map Prod.fst) S i) ∧
      provIsValid (l1.map Prod.fst) S (borrowProv (liveIn.map Prod.fst) S j) ∧
      S_out = S ∧ P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S (.array et) [arr]
    | .takeOwned t ty, S_out, P_out =>
      HeapConsumeSlotOrOwned (liveIn.map Prod.fst) S t ((consumeAtomUncond liveIn t).map Prod.fst) S_out ∧
      P_out = carriedBorrowProv prog (liveIn.map Prod.fst) S ty [t]
    | .dropVal t _, S_out, P_out =>
      HeapConsumeSlotOrOwned (liveIn.map Prod.fst) S t ((consumeAtomUncond liveIn t).map Prod.fst) S_out ∧
      P_out = SlotProv.opaque
    | .freeShallow t, S_out, P_out =>
      HeapConsumeAtomUncond (liveIn.map Prod.fst) t ((consumeAtomUncond liveIn t).map Prod.fst) ∧
      S_out = S ∧ P_out = SlotProv.opaque
    | .letVal name ty rhs body, S_out, P_out =>
      ∃ S1 P1 S2, AffineValid prog liveIn S rhs S1 P1 ∧
      S_out = exitLetSlotState prog name ty S2 ∧
      (ty.isBorrow = true -> rhs.ty.isBorrow = true) ∧
      ∀ fuel uid, exprDepth rhs ≤ fuel ->
        let r := insertDropsExpr fuel prog liveIn uid rhs
        r.2.2.1 = false ->
        ((prog.needsDrop ty = true ∨ tyCanCarryBorrowCore prog ty = true) -> freshBinderForState (r.2.1.map Prod.fst) S1 name) ∧
        notRetName name ∧
        (let lBodyIn := if prog.needsDrop ty then (name, ty) :: r.2.1 else r.2.1
         let S_body := bindSlotProv prog S1 name ty P1
         AffineValid prog lBodyIn S_body body S2 P_out ∧
         (exprDepth body ≤ fuel ->
          let rb := insertDropsExpr fuel prog lBodyIn r.2.2.2 body
          rb.2.2.1 = false -> rb.2.1.any (fun (n, _) => n == name) = true ->
            prog.needsDrop ty = true ∧ noConsumedFields S2 name ∧
            provIsValid ((rb.2.1.map Prod.fst).filter (fun n => !([(name, ty)].any (·.1 == n)))) S2 P_out ∧
            ∀ a, rb.1 = .atom a ->
              atomNotDeadSlot ((lBodyIn.map Prod.fst).filter (fun n => !([(name, ty)].any (·.1 == n)))) S_body a))
    | .caseBool s t f resTy, S_out, P_out =>
      HeapReadAtom prog (liveIn.map Prod.fst) S s ∧
      provIsValid (liveIn.map Prod.fst) S (borrowProv (liveIn.map Prod.fst) S s) ∧
      (tyCanCarryBorrowCore prog resTy = false -> P_out.origins = []) ∧
      (resTy.isBorrow = false -> (∀ o p cc, (o, p, cc) ∈ P_out.origins -> cc = false) ∧ (P_out.origins ≠ [] -> P_out.hasUnknown = true)) ∧
      normalizeProv P_out = P_out ∧
      noRetInState S_out ∧ noRetInProv P_out ∧
      ∃ S1 S2 P1 P2, AffineValid prog liveIn S t S1 P1 ∧ AffineValid prog liveIn S f S2 P2 ∧
        slotStateValidJoin S S_out S1 ∧ slotStateValidJoin S S_out S2 ∧
        provSub P1 P_out ∧ provSub P2 P_out ∧
        (∀ fuel uid, exprDepth t ≤ fuel -> exprDepth f ≤ fuel ->
          let rT := insertDropsExpr fuel prog liveIn uid t
          let rF := insertDropsExpr fuel prog liveIn rT.2.2.2 f
          (∀ o p cc, (o, p, cc) ∈ P_out.origins ->
            (rT.2.2.1 = false ∧ ∃ c1, (o, p, c1) ∈ P1.origins) ∨
            (rF.2.2.1 = false ∧ ∃ c2, (o, p, c2) ∈ P2.origins)) ∧
          (rT.2.2.1 = false -> rF.2.2.1 = false ->
            let common := liveIn.filter fun (n, _) => rT.2.1.any (·.1 == n) && rF.2.1.any (·.1 == n)
            let extraT := rT.2.1.filter fun (n, _) => !(common.any (·.1 == n))
            let extraF := rF.2.1.filter fun (n, _) => !(common.any (·.1 == n))
            noConsumedIn extraT S1 ∧ noConsumedIn extraF S2 ∧
            provIsValid ((rT.2.1.map Prod.fst).filter (fun n => !(extraT.any (·.1 == n)))) S1 P1 ∧
            provIsValid ((rF.2.1.map Prod.fst).filter (fun n => !(extraF.any (·.1 == n)))) S2 P2 ∧
            (∀ a, rT.1 = .atom a -> atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extraT.any (·.1 == n)))) S a) ∧
            (∀ a, rF.1 = .atom a -> atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extraF.any (·.1 == n)))) S a)))
    | .caseInt s brs defBr resTy, S_out, P_out =>
      HeapReadAtom prog (liveIn.map Prod.fst) S s ∧
      provIsValid (liveIn.map Prod.fst) S (borrowProv (liveIn.map Prod.fst) S s) ∧
      (tyCanCarryBorrowCore prog resTy = false -> P_out.origins = []) ∧
      (resTy.isBorrow = false -> (∀ o p cc, (o, p, cc) ∈ P_out.origins -> cc = false) ∧ (P_out.origins ≠ [] -> P_out.hasUnknown = true)) ∧
      normalizeProv P_out = P_out ∧
      noRetInState S_out ∧ noRetInProv P_out ∧
      ∃ brInfos Sdef Pdef,
        AffineValidBranches prog liveIn S S_out P_out brs brInfos ∧
        AffineValid prog liveIn S defBr Sdef Pdef ∧
        slotStateValidJoin S S_out Sdef ∧ provSub Pdef P_out ∧
        (∀ o p cc, (o, p, cc) ∈ P_out.origins ->
          (∃ sp ∈ brInfos, ∃ c1, (o, p, c1) ∈ sp.2.origins) ∨
          (∃ c2, (o, p, c2) ∈ Pdef.origins)) ∧
        (∀ fuel uid, exprDepth defBr ≤ fuel ->
          let rD := insertDropsExpr fuel prog liveIn uid defBr
          (rD.2.2.1 = true -> Pdef.origins = []) ∧
          (rD.2.2.1 = false ->
            noConsumedIn rD.2.1 Sdef ∧
            (∀ extra : LiveSet,
              (∀ n ∈ extra.map Prod.fst, n ∈ rD.2.1.map Prod.fst) ->
              provIsValid ((rD.2.1.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) Sdef Pdef) ∧
            ∀ a, rD.1 = .atom a -> ∀ extra : LiveSet,
              (∀ n ∈ extra.map Prod.fst, n ∈ rD.2.1.map Prod.fst) ->
              atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a))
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
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => exact List.Sublist.refl _
  | var vn vt =>
    simp only [consumeAtom]
    split
    · rw [map_fst_removeLive]; exact list_filter_sublist _ _
    · exact List.Sublist.refl _

theorem consumeAtomUncond_sublist (live : LiveSet) (a : Atom) :
    ((consumeAtomUncond live a).map Prod.fst).Sublist (live.map Prod.fst) := by
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => exact List.Sublist.refl _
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
    | callDirect _ args _ | callForeign _ args _ | primCall _ args _ | makeClosure _ args _ | callClosure _ args _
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
      | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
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
    | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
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
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => exact hp
  | var vn vt =>
    simp only [consumeAtom] at hp
    split at hp
    · exact (List.mem_filter.mp hp).1
    · exact hp

private theorem consumeAtomUncond_mem {live : LiveSet} {a : Atom} {p : String × Ty}
    (hp : p ∈ consumeAtomUncond live a) : p ∈ live := by
  cases a with
  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => exact hp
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
    | callDirect _ args _ | callForeign _ args _ | primCall _ args _ | makeClosure _ args _ | callClosure _ args _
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
    drop-requiring entry handles `liveIn` (none named `_ret_*`), and `_ret_*`-free tree capability
    state `S`, `insertDropsExpr` produces `e'` such that:
    - If `div = true`: `e'` diverges safely for ANY target `(H_any, C_any, P_any)`.
    - If `div = false`: `e'` satisfies `HeapBalanced prog (liveIn.map Prod.fst) S e' (liveOut.map Prod.fst) S_out P_out`
      AND preserves `noRetInState S_out ∧ noRetInProv P_out` (**zero double-frees, zero alias
      double-frees, zero clone/borrow/proj/tag/call/return UAF including non-atom returns and
      compound `.borrow` RHSs, zero owned-or-borrow shadow double-frees, zero owner-name
      resurrection, zero borrow-param or `.borrowVal` or joined-borrow drops, zero whole-drop
      after partial field drop, and zero leaks of local `letVal`s!**). -/
theorem insertDropsExpr_heap_balanced (fuel : Nat) (prog : CoreProgram)
    (liveIn : LiveSet) (S : SlotState) (uid : Nat) (e : CoreExpr)
    (S_out : SlotState) (P_out : SlotProv)
    (hDepth : exprDepth e ≤ fuel)
    (hNd : (liveIn.map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ liveIn.map Prod.fst, notRetName n)
    (hAllND : LiveAllNeedsDrop prog liveIn)
    (hNoRetS : noRetInState S)
    (hAff : AffineValid prog liveIn S e S_out P_out) :
    let res := insertDropsExpr fuel prog liveIn uid e
    if res.2.2.1 then
      ∀ (H_any : List String) (C_any : List (String × List FieldStep)),
        HeapBalanced prog (liveIn.map Prod.fst) S res.1 H_any { slots := S.slots, consumed := C_any } SlotProv.bottom
    else
      HeapBalanced prog (liveIn.map Prod.fst) S res.1 (res.2.1.map Prod.fst) S_out P_out ∧
      noRetInState S_out ∧
      noRetInProv P_out ∧
      (P_out.origins ≠ [] ∨ P_out.hasUnknown = true) := by
  induction fuel generalizing liveIn S uid e S_out P_out with
  | zero =>
    cases e <;> simp [exprDepth] at hDepth
  | succ f' ih =>
    have hStoredNoRet : ∀ t, ∀ o p cc, (o, p, cc) ∈ storedSlotsOf S t -> notRetName o := by
      intro t o p cc hm
      cases t with
      | var vn vt =>
        rcases List.mem_map.mp hm with ⟨c, hcF, heq⟩
        injection heq with ho _; subst ho
        exact (hNoRetS.1 c (List.mem_filter.mp hcF).1).2
      | _ => cases hm
    have hProjNoRet : ∀ t mn? step, noRetInProv (normalizeProv (projProv prog (liveIn.map Prod.fst) S t mn? step)) := by
      intro t mn? step o p cc hm
      rcases mem_normalizeProv_iff.mp ⟨cc, hm⟩ with ⟨cc0, hInP⟩
      unfold projProv at hInP
      rcases List.mem_append.mp hInP with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hInT, heq⟩
        injection heq with ho _; subst ho
        exact resolveSlotTargets_noRet (liveIn.map Prod.fst) S t hNoRet hNoRetS o' p' cc' hInT
      · cases t with
        | var vn vt =>
          dsimp only at h2
          split at h2
          · exact hStoredNoRet (.var vn vt) o p cc0 h2
          · cases h2
        | _ => cases h2
    have hBorrowNoRet : ∀ t, noRetInProv (borrowProv (liveIn.map Prod.fst) S t) := by
      intro t o p cc hm
      unfold borrowProv at hm
      rcases List.mem_append.mp hm with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨⟨o', p', cc'⟩, hInT, heq⟩
        injection heq with ho _; subst ho
        exact resolveSlotTargets_noRet (liveIn.map Prod.fst) S t hNoRet hNoRetS o' p' cc' hInT
      · cases t with
        | var vn vt =>
          dsimp only at h2
          split at h2
          · exact hStoredNoRet (.var vn vt) o p cc h2
          · cases h2
        | _ => cases h2
    have hCarriedNoRet : ∀ resTy atoms, noRetInProv (carriedBorrowProv prog (liveIn.map Prod.fst) S resTy atoms) := by
      intro resTy atoms o p cc hm
      unfold carriedBorrowProv at hm
      split at hm
      · rcases List.mem_flatMap.mp hm with ⟨a, _, ha⟩
        unfold atomCarriedOrigins at ha
        split at ha
        · exact hBorrowNoRet a o p cc ha
        · exact hStoredNoRet a o p cc ha
      · cases hm
    have hProjNonEmpty : ∀ t mn? step,
        (normalizeProv (projProv prog (liveIn.map Prod.fst) S t mn? step)).origins ≠ [] ∨
        (normalizeProv (projProv prog (liveIn.map Prod.fst) S t mn? step)).hasUnknown = true := by
      intro t mn? step
      rw [normalizeProv_hasUnknown]
      rcases resolveSlotTargets_nonEmptyOrUnk (liveIn.map Prod.fst) S t with hNe | hUnk
      · left; intro hNil
        have hP := (normalizeProv_origins_nil_iff _).mp hNil
        unfold projProv at hP
        have hLeftNil := (List.append_eq_nil_iff.mp hP).1
        exact hNe (List.map_eq_nil_iff.mp hLeftNil)
      · exact Or.inr (by simp [projProv, hUnk])
    have hBorrowNonEmpty : ∀ t,
        (borrowProv (liveIn.map Prod.fst) S t).origins ≠ [] ∨
        (borrowProv (liveIn.map Prod.fst) S t).hasUnknown = true := by
      intro t
      rcases resolveSlotTargets_nonEmptyOrUnk (liveIn.map Prod.fst) S t with hNe | hUnk
      · left; intro hNil
        unfold borrowProv at hNil
        exact hNe (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hNil).1)
      · exact Or.inr hUnk
    cases e with
    | atom a =>
      unfold insertDropsExpr; dsimp only
      rcases hAff with ⟨hC, rfl, rfl, _⟩
      refine ⟨.atom hC, hNoRetS, ?_, ?_⟩
      · split
        · intro o p cc hm
          rcases mem_normalizeProv_iff.mp ⟨cc, hm⟩ with ⟨cc0, hInA⟩
          exact atomProv_noRet prog (liveIn.map Prod.fst) S_out a hNoRet hNoRetS o p cc0 hInA
        · exact hCarriedNoRet a.ty [a]
      · split
        · rw [normalizeProv_hasUnknown]
          rcases atomProv_nonEmptyOrUnk prog (liveIn.map Prod.fst) S_out a with hNe | hUnk
          · left; intro hNil; exact hNe ((normalizeProv_origins_nil_iff _).mp hNil)
          · exact Or.inr hUnk
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | stringLit _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨rfl, rfl⟩
      exact ⟨.stringLit, hNoRetS, (fun _ _ _ h => by cases h), Or.inr rfl⟩
    | unary _ _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.unary hC, hNoRetS, (fun _ _ _ h => by cases h), Or.inr rfl⟩
    | binary _ l r ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      refine ⟨.binary hC, hNoRetS, ?_, ?_⟩
      · split
        · intro o p cc hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hBorrowNoRet l o p cc h1
          · exact hBorrowNoRet r o p cc h2
        · exact hCarriedNoRet ty [l, r]
      · split
        · exact Or.inr rfl
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | callDirect _ args ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      refine ⟨.callDirect hC, hNoRetS, ?_, ?_⟩
      · split
        · intro o p cc hm
          rcases List.mem_flatMap.mp hm with ⟨a, _, ha⟩
          exact hBorrowNoRet a o p cc ha
        · exact hCarriedNoRet ty args
      · split
        · exact Or.inr rfl
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | callForeign _ args ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      refine ⟨.callForeign hC, hNoRetS, ?_, ?_⟩
      · split
        · intro o p cc hm
          rcases List.mem_flatMap.mp hm with ⟨a, _, ha⟩
          exact hBorrowNoRet a o p cc ha
        · exact hCarriedNoRet ty args
      · split
        · exact Or.inr rfl
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | primCall _ args ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      refine ⟨.primCall hC, hNoRetS, ?_, ?_⟩
      · split
        · intro o p cc hm
          rcases List.mem_flatMap.mp hm with ⟨a, _, ha⟩
          exact hBorrowNoRet a o p cc ha
        · exact hCarriedNoRet ty args
      · split
        · exact Or.inr rfl
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | makeClosure _ args ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.makeClosure hC, hNoRetS, hCarriedNoRet ty args, Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | callClosure cal args ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, hR, hPV, rfl, rfl⟩
      refine ⟨.callClosure hC hR hPV, hNoRetS, ?_, ?_⟩
      · split
        · intro o p cc hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hBorrowNoRet cal o p cc h1
          · rcases List.mem_flatMap.mp h2 with ⟨a, _, ha⟩
            exact hBorrowNoRet a o p cc ha
        · exact hCarriedNoRet ty (cal :: args)
      · split
        · exact Or.inr rfl
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | makeTuple elems ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.makeTuple hC, hNoRetS, hCarriedNoRet ty elems, Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | tupleProj t idx ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl, rfl⟩
      refine ⟨.tupleProj hR, hNoRetS, ?_, ?_⟩
      · split
        · exact hProjNoRet t none (.tuple idx)
        · exact hCarriedNoRet ty [t]
      · split
        · exact hProjNonEmpty t none (.tuple idx)
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | makeRecord _ fs ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.makeRecord hC, hNoRetS, hCarriedNoRet ty fs, Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | recordProj t mn idx ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl, rfl⟩
      refine ⟨.recordProj hR, hNoRetS, ?_, ?_⟩
      · split
        · exact hProjNoRet t (some mn) (.record idx)
        · exact hCarriedNoRet ty [t]
      · split
        · exact hProjNonEmpty t (some mn) (.record idx)
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | recordSetInPlace t _ _ v ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.recordSetInPlace hC, hNoRetS, hCarriedNoRet ty [t, v], Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | makeCtor _ _ fs ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.makeCtor hC, hNoRetS, hCarriedNoRet ty fs, Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | ctorTag _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl, rfl⟩
      exact ⟨.ctorTag hR, hNoRetS, (fun _ _ _ h => by cases h), Or.inr rfl⟩
    | ctorProj t mn tag idx ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl, rfl⟩
      refine ⟨.ctorProj hR, hNoRetS, ?_, ?_⟩
      · split
        · exact hProjNoRet t (some mn) (.ctor tag idx)
        · exact hCarriedNoRet ty [t]
      · split
        · exact hProjNonEmpty t (some mn) (.ctor tag idx)
        · exact Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)
    | makeArray elems et =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.makeArray hC, hNoRetS, hCarriedNoRet (.array et) elems, Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | arraySet arr _ val et =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, hIdx, hPVIdx, rfl, rfl⟩
      exact ⟨.arraySet hC hIdx hPVIdx, hNoRetS, hCarriedNoRet (.array et) [arr, val], Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | arraySwap arr _ _ et =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, hI, hJ, hPVI, hPVJ, rfl, rfl⟩
      exact ⟨.arraySwap hC hI hJ hPVI hPVJ, hNoRetS, hCarriedNoRet (.array et) [arr], Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | borrowVal t ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl, rfl⟩
      refine ⟨.borrowVal hR, hNoRetS, ?_, ?_⟩
      · split
        · exact hBorrowNoRet t
        · intro _ _ _ h; cases h
      · split
        · exact hBorrowNonEmpty t
        · exact Or.inr rfl
    | takeOwned t ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hStep, rfl⟩
      exact ⟨.takeOwned hStep, noRetInState_slotOrOwned hNoRetS hStep,
             hCarriedNoRet ty [t], Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | cloneVal t ty =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hR, rfl, rfl⟩
      exact ⟨.cloneVal hR, hNoRetS, hCarriedNoRet ty [t], Or.inr (carriedBorrowProv_hasUnknown _ _ _ _ _)⟩
    | dropVal _ _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hStep, rfl⟩
      exact ⟨.dropVal hStep, noRetInState_slotOrOwned hNoRetS hStep,
             (fun _ _ _ h => by cases h), Or.inr rfl⟩
    | freeShallow _ =>
      unfold insertDropsExpr; dsimp only; rcases hAff with ⟨hC, rfl, rfl⟩
      exact ⟨.freeShallow hC, hNoRetS, (fun _ _ _ h => by cases h), Or.inr rfl⟩
    | trap _ _ =>
      unfold insertDropsExpr; dsimp only
      intro H_any C_any
      exact .trap C_any
    | letVal name ty rhs body =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthR : exprDepth rhs ≤ f' := by split at hDepth <;> omega
      have hDepthB : exprDepth body ≤ f' := by split at hDepth <;> omega
      rcases hAff with ⟨S1, P1, S2, hAffR, rfl, hBorrowTy, hAffBodyFn⟩
      unfold insertDropsExpr; dsimp only
      have hR := ih liveIn S uid rhs S1 P1 hDepthR hNd hNoRet hAllND hNoRetS hAffR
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
          rcases hR with ⟨hR_HB, hNoRetS1, hNoRetP1, _⟩
          have hRhsTyEq : rhs'.ty = rhs.ty := by
            have ht := insertDropsExpr_ty_eq f' prog liveIn uid rhs hDepthR (by rw [hRRes])
            rw [hRRes] at ht; exact ht
          have hBorrowTy' : ty.isBorrow = true -> rhs'.ty.isBorrow = true := by
            rw [hRhsTyEq]; exact hBorrowTy
          have hAff2 := hAffBodyFn f' uid hDepthR (by rw [hRRes])
          rw [hRRes] at hAff2; dsimp only at hAff2
          rcases hAff2 with ⟨hFreshName, hNameNoRet, hAffBody, hBodyExitWhole⟩
          let lBodyIn := if prog.needsDrop ty then (name, ty) :: lR else lR
          let S_body := bindSlotProv prog S1 name ty P1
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
            noRetInState_bindSlotProv prog S1 name ty P1 hNameNoRet hNoRetS1 hNoRetP1
          have hB := ih lBodyIn S_body u1 body S2 P_out hDepthB hNdBodyIn hNoRetBodyIn hAllNDBodyIn hNoRetSBody hAffBody
          have hSubB := insertDropsExpr_liveOut_sublist f' prog lBodyIn u1 body
          cases hBRes : insertDropsExpr f' prog lBodyIn u1 body with
          | mk body' restB =>
            rcases restB with ⟨lB, dB, u2⟩
            rw [hBRes] at hB hSubB; dsimp only at hB hSubB
            cases dB with
            | true =>
              simp only [↓reduceIte] at hB ⊢
              intro H_any C_any
              have hS1Slots : S1.slots = S.slots := heapBalanced_slots_eq hR_HB
              have hExitDiv : exitLetSlotState prog name ty { slots := S_body.slots, consumed := C_any } =
                  { slots := S.slots, consumed := C_any } := by
                have hSl := exitLetSlotState_cancel prog S1 { slots := S_body.slots, consumed := C_any } name ty P1
                  (fun hC c hc => (hFreshName (Or.inr hC)).2.1 c hc |>.1) rfl
                have hCo : (exitLetSlotState prog name ty { slots := S_body.slots, consumed := C_any }).consumed = C_any := by
                  unfold exitLetSlotState; split <;> rfl
                cases hE : exitLetSlotState prog name ty { slots := S_body.slots, consumed := C_any } with
                | mk sl' co' =>
                  rw [hE] at hSl hCo; dsimp only at hSl hCo
                  rw [hSl, hS1Slots, hCo]
              rw [← hExitDiv]
              refine .letVal hR_HB hFreshName hBorrowTy' ?_
              rw [← hMapBodyIn]
              exact hB H_any C_any
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
              rcases hB with ⟨hB_HB, hNoRetS2, hNoRetPout, hBNonEmpty⟩
              refine ⟨?_, noRetInState_exitLetSlotState prog S2 name ty hNoRetS2, hNoRetPout, ?_⟩
              · refine .letVal hR_HB hFreshName hBorrowTy' ?_
                rw [← hMapBodyIn]
                cases hStill : lB.any (fun (n, _) => n == name) with
                | true =>
                  simp only [↓reduceIte]
                  have hNameInLB : name ∈ lB.map Prod.fst := by
                    rcases List.any_eq_true.mp hStill with ⟨⟨bn, bt⟩, hbIn, hbEq⟩
                    have heq : bn = name := beq_iff_eq.mp hbEq
                    exact List.mem_map.mpr ⟨(bn, bt), hbIn, heq⟩
                  have hExitInfo := hBodyExitWhole hDepthB (by rw [hBRes]) (by rw [hBRes]; exact hStill)
                  rw [hBRes] at hExitInfo; dsimp only at hExitInfo
                  have hDropsSub : ∀ n ∈ ([(name, ty)] : LiveSet).map Prod.fst, n ∈ lB.map Prod.fst := by
                    intro n hn; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hn; subst hn; exact hNameInLB
                  have hDropsNd : (([(name, ty)] : LiveSet).map Prod.fst).Nodup := by simp
                  have hDropsND : LiveAllNeedsDrop prog [(name, ty)] := by
                    intro p hp; simp at hp; subst hp; exact hExitInfo.1
                  have hDropsWhole : noConsumedIn [(name, ty)] S2 := by
                    intro n hn; simp at hn; subst hn; exact hExitInfo.2.1
                  have hFreshRet : s!"_ret_{u2}" ∉ lB.map Prod.fst := fun hm =>
                    hNoRetBodyIn _ (hSubB.subset hm) ⟨u2, rfl⟩
                  have hAtomDisj : ∀ a, body' = .atom a ->
                      atomNotDeadSlot ((lBodyIn.map Prod.fst).filter (fun n => !([(name, ty)].any (·.1 == n)))) S_body a ∧
                      match a with
                      | .var n t => prog.needsDrop t = true -> n ∉ ([(name, ty)] : LiveSet).map Prod.fst
                      | _ => True := by
                    intro a ha
                    refine ⟨hExitInfo.2.2.2 a ha, ?_⟩
                    have hNDAtom := insertDropsExpr_atom_not_in_liveOut f' prog lBodyIn u1 body hDepthB
                      (by rw [hBRes]) a (by rw [hBRes]; exact ha)
                    rw [hBRes] at hNDAtom; dsimp only at hNDAtom
                    cases a with
                    | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
                    | var vn vt =>
                      intro hND hInSingle
                      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hInSingle
                      subst hInSingle
                      exact hNDAtom hND hNameInLB
                  have hWrap := heapBalanced_wrapDropsAtExit prog [(name, ty)] body' u2
                    (lBodyIn.map Prod.fst) (lB.map Prod.fst) S_body S2 P_out
                    hNoRetS2 hB_HB hDropsSub hDropsNd hDropsND hDropsWhole hFreshRet
                    hExitInfo.2.2.1 hBNonEmpty hAtomDisj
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
              · exact hBNonEmpty
    | caseBool scrut onT onF resTy =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthT : exprDepth onT ≤ f' := by split at hDepth <;> omega
      have hDepthF : exprDepth onF ≤ f' := by split at hDepth <;> omega
      rcases hAff with ⟨hScrut, hPVScrut, hNCOut, hNBOut, hNormOut, hNoRetSout, hNoRetPout, S1, S2, P1, P2,
                        hAffT, hAffF, hJoinT, hJoinF, hProvT, hProvF, hExtraWhole⟩
      unfold insertDropsExpr; dsimp only
      have hT := ih liveIn S uid onT S1 P1 hDepthT hNd hNoRet hAllND hNoRetS hAffT
      have hSubT := insertDropsExpr_liveOut_sublist f' prog liveIn uid onT
      have hMemT := insertDropsExpr_liveOut_mem f' prog liveIn uid onT
      cases hTRes : insertDropsExpr f' prog liveIn uid onT with
      | mk t' restT =>
        rcases restT with ⟨lT, dT, u1⟩
        rw [hTRes] at hT hSubT hMemT; dsimp only at hT hSubT hMemT
        have hF := ih liveIn S u1 onF S2 P2 hDepthF hNd hNoRet hAllND hNoRetS hAffF
        have hSubF := insertDropsExpr_liveOut_sublist f' prog liveIn u1 onF
        have hMemF := insertDropsExpr_liveOut_mem f' prog liveIn u1 onF
        cases hFRes : insertDropsExpr f' prog liveIn u1 onF with
        | mk f'' restF =>
          rcases restF with ⟨lF, dF, u2⟩
          rw [hFRes] at hF hSubF hMemF; dsimp only at hF hSubF hMemF
          have hEWAll := hExtraWhole f' uid hDepthT hDepthF
          rw [hTRes] at hEWAll; dsimp only at hEWAll; rw [hFRes] at hEWAll; dsimp only at hEWAll
          cases dT with
          | true =>
            cases dF with
            | true =>
              simp only [Bool.and_self, ↓reduceIte] at hT hF ⊢
              intro H_any C_any
              exact .caseBool hScrut hPVScrut (hT H_any C_any) (hF H_any C_any)
                (slotStateValidJoin_refl rfl) (slotStateValidJoin_refl rfl)
                (fun _ => rfl) (fun _ => ⟨(fun _ _ _ h => by cases h), (fun h => absurd rfl h)⟩) rfl (provSub_bottom _) (provSub_bottom _)
                (fun _ _ _ h => by cases h)
            | false =>
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
              rcases hF with ⟨hF_HB, _, _, hFNonEmpty⟩
              have hSoutEq : { slots := S.slots, consumed := S_out.consumed } = S_out := by
                cases S_out with | mk sl co => dsimp only [slotStateValidJoin] at hJoinF ⊢; rw [← hJoinF.1]
              have hT_HB := hT (lF.map Prod.fst) S_out.consumed
              rw [hSoutEq] at hT_HB
              have hUpper : ∀ o p cc, (o, p, cc) ∈ P_out.origins ->
                  (∃ c1, (o, p, c1) ∈ SlotProv.bottom.origins) ∨ (∃ c2, (o, p, c2) ∈ P2.origins) := by
                intro o p cc hm
                rcases hEWAll.1 o p cc hm with ⟨hBad, _⟩ | ⟨_, hIn2⟩
                · cases hBad
                · exact Or.inr hIn2
              exact ⟨.caseBool hScrut hPVScrut hT_HB hF_HB (slotStateValidJoin_refl hJoinF.1) hJoinF
                       hNCOut hNBOut hNormOut (provSub_bottom _) hProvF hUpper,
                     hNoRetSout, hNoRetPout, provSub_nonEmptyOrUnk hProvF hFNonEmpty⟩
          | false =>
            cases dF with
            | true =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
              rcases hT with ⟨hT_HB, _, _, hTNonEmpty⟩
              have hSoutEq : { slots := S.slots, consumed := S_out.consumed } = S_out := by
                cases S_out with | mk sl co => dsimp only [slotStateValidJoin] at hJoinT ⊢; rw [← hJoinT.1]
              have hF_HB := hF (lT.map Prod.fst) S_out.consumed
              rw [hSoutEq] at hF_HB
              have hUpper : ∀ o p cc, (o, p, cc) ∈ P_out.origins ->
                  (∃ c1, (o, p, c1) ∈ P1.origins) ∨ (∃ c2, (o, p, c2) ∈ SlotProv.bottom.origins) := by
                intro o p cc hm
                rcases hEWAll.1 o p cc hm with ⟨_, hIn1⟩ | ⟨hBad, _⟩
                · exact Or.inl hIn1
                · cases hBad
              exact ⟨.caseBool hScrut hPVScrut hT_HB hF_HB hJoinT (slotStateValidJoin_refl hJoinT.1)
                       hNCOut hNBOut hNormOut hProvT (provSub_bottom _) hUpper,
                     hNoRetSout, hNoRetPout, provSub_nonEmptyOrUnk hProvT hTNonEmpty⟩
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
              rcases hT with ⟨hT_HB, hNoRetS1, _, hTNonEmpty⟩
              rcases hF with ⟨hF_HB, hNoRetS2, _, hFNonEmpty⟩
              let commonLive := liveIn.filter fun (n, _) => lT.any (·.1 == n) && lF.any (·.1 == n)
              let extraT := lT.filter fun (n, _) => !(commonLive.any (·.1 == n))
              let extraF := lF.filter fun (n, _) => !(commonLive.any (·.1 == n))
              let u3 := (wrapDropsAtExit extraT t' u2).2
              have hEW := hEWAll.2 rfl rfl
              have hUpper : ∀ o p cc, (o, p, cc) ∈ P_out.origins ->
                  (∃ c1, (o, p, c1) ∈ P1.origins) ∨ (∃ c2, (o, p, c2) ∈ P2.origins) := by
                intro o p cc hm
                rcases hEWAll.1 o p cc hm with ⟨_, h1⟩ | ⟨_, h2⟩
                · exact Or.inl h1
                · exact Or.inr h2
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
                (liveIn.map Prod.fst) (lT.map Prod.fst) S S1 P1
                hNoRetS1 hT_HB
                (fun n hn => (sublist_map_filter_fst lT _).subset hn)
                (hNdT.sublist (sublist_map_filter_fst lT _))
                hExtraTND hEW.1
                (fun hm => hNoRet _ (hSubT.subset hm) ⟨u2, rfl⟩)
                hEW.2.2.1 hTNonEmpty
                (fun a ha => by
                  refine ⟨hEW.2.2.2.2.1 a ha, ?_⟩
                  have hNA := insertDropsExpr_atom_not_in_liveOut f' prog liveIn uid onT hDepthT
                    (by rw [hTRes]) a (by rw [hTRes]; exact ha)
                  rw [hTRes] at hNA; dsimp only at hNA
                  cases a with
                  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lT _).subset hm))
              rw [filter_extra_eq_common liveIn lT commonLive hNd hSubT hSubC hCInT] at hWrapT
              have hWrapF := heapBalanced_wrapDropsAtExit prog extraF f'' u3
                (liveIn.map Prod.fst) (lF.map Prod.fst) S S2 P2
                hNoRetS2 hF_HB
                (fun n hn => (sublist_map_filter_fst lF _).subset hn)
                (hNdF.sublist (sublist_map_filter_fst lF _))
                hExtraFND hEW.2.1
                (fun hm => hNoRet _ (hSubF.subset hm) ⟨u3, rfl⟩)
                hEW.2.2.2.1 hFNonEmpty
                (fun a ha => by
                  refine ⟨hEW.2.2.2.2.2 a ha, ?_⟩
                  have hNA := insertDropsExpr_atom_not_in_liveOut f' prog liveIn u1 onF hDepthF
                    (by rw [hFRes]) a (by rw [hFRes]; exact ha)
                  rw [hFRes] at hNA; dsimp only at hNA
                  cases a with
                  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lF _).subset hm))
              rw [filter_extra_eq_common liveIn lF commonLive hNd hSubF hSubC hCInF] at hWrapF
              exact ⟨.caseBool hScrut hPVScrut hWrapT hWrapF hJoinT hJoinF hNCOut hNBOut hNormOut hProvT hProvF hUpper,
                     hNoRetSout, hNoRetPout, provSub_nonEmptyOrUnk hProvT hTNonEmpty⟩
    | caseInt scrut brs defBr resTy =>
      simp only [exprDepth, Nat.max_def] at hDepth
      have hDepthBrs : exprBranchesDepth brs ≤ f' := by split at hDepth <;> omega
      have hDepthDef : exprDepth defBr ≤ f' := by split at hDepth <;> omega
      rcases hAff with ⟨hScrut, hPVScrut, hNCOut, hNBOut, hNormOut, hNoRetSout, hNoRetPout,
                        brInfos, Sdef, Pdef, hAffBrs, hAffDef, hJoinDef, hProvDef, hUpperDef, hDefWhole⟩
      unfold insertDropsExpr; dsimp only
      have hProcF2 : ∀ (bs : List (Int × CoreExpr)) (infos : List (SlotState × SlotProv)) (u : Nat),
          exprBranchesDepth bs ≤ f' ->
          AffineValidBranches prog liveIn S S_out P_out bs infos ->
          PairwiseRel (fun (_, e', lBr, dBr) (Sbr, Pbr) =>
            ((lBr.map Prod.fst).Sublist (liveIn.map Prod.fst)) ∧
            (∀ p ∈ lBr, p ∈ liveIn) ∧
            (if dBr then
              Pbr.origins = [] ∧
              ∀ (H_any : List String) (C_any : List (String × List FieldStep)),
                HeapBalanced prog (liveIn.map Prod.fst) S e' H_any { slots := S.slots, consumed := C_any } SlotProv.bottom
             else
              slotStateValidJoin S S_out Sbr ∧ provSub Pbr P_out ∧
              noConsumedIn lBr Sbr ∧ noRetInState Sbr ∧
              HeapBalanced prog (liveIn.map Prod.fst) S e' (lBr.map Prod.fst) Sbr Pbr ∧
              (Pbr.origins ≠ [] ∨ Pbr.hasUnknown = true) ∧
              (∀ extra : LiveSet,
                (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                provIsValid ((lBr.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) Sbr Pbr) ∧
              (∀ a, e' = .atom a -> ∀ extra : LiveSet,
                (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a) ∧
              (∀ a, e' = .atom a -> match a with
                | .var vn vt => prog.needsDrop vt = true -> vn ∉ lBr.map Prod.fst
                | _ => True)))
            (insertDropsBranches f' prog liveIn u bs).1 infos := by
        intro bs
        induction bs with
        | nil =>
          intro infos u _ hAB
          cases infos with
          | nil => exact .nil
          | cons _ _ => cases hAB
        | cons kv rest ihb =>
          rcases kv with ⟨kb, br⟩
          intro infos u hDB hAB
          cases infos with
          | nil => cases hAB
          | cons sp restInfos =>
            rcases sp with ⟨Sbr, Pbr⟩
            simp only [exprBranchesDepth, Nat.max_def] at hDB
            have hD1 : exprDepth br ≤ f' := by split at hDB <;> omega
            have hDR : exprBranchesDepth rest ≤ f' := by split at hDB <;> omega
            unfold insertDropsBranches; dsimp only
            rcases hAB with ⟨⟨hAffBr, hJoinBr, hProvBr, hBrWhole⟩, hABRest⟩
            apply PairwiseRel.cons
            · refine ⟨insertDropsExpr_liveOut_sublist f' prog liveIn u br,
                      insertDropsExpr_liveOut_mem f' prog liveIn u br, ?_⟩
              have hHB := ih liveIn S u br Sbr Pbr hD1 hNd hNoRet hAllND hNoRetS hAffBr
              have hBWAll := hBrWhole f' u hD1
              cases hdb : (insertDropsExpr f' prog liveIn u br).2.2.1 with
              | true =>
                simp only [hdb, ↓reduceIte] at hHB ⊢
                exact ⟨hBWAll.1 hdb, hHB⟩
              | false =>
                simp only [hdb, Bool.false_eq_true, ↓reduceIte] at hHB ⊢
                have hBW := hBWAll.2 hdb
                exact ⟨hJoinBr, hProvBr, hBW.1, hHB.2.1, hHB.1, hHB.2.2.2, hBW.2.1, hBW.2.2,
                       insertDropsExpr_atom_not_in_liveOut f' prog liveIn u br hD1 hdb⟩
            · exact ihb restInfos _ hDR hABRest
      have hBrsF2 := hProcF2 brs brInfos uid hDepthBrs hAffBrs
      cases hProcRes : insertDropsBranches f' prog liveIn uid brs with
      | mk proc u1 =>
        rw [hProcRes] at hBrsF2; dsimp only at hBrsF2
        have hDefOk := ih liveIn S u1 defBr Sdef Pdef hDepthDef hNd hNoRet hAllND hNoRetS hAffDef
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
            intro H_any C_any
            have hDivF2 : ∀ (ps : List (Int × CoreExpr × LiveSet × Bool)) (infos : List (SlotState × SlotProv)),
                PairwiseRel (fun (_, e', lBr, dBr) (Sbr, Pbr) =>
                  ((lBr.map Prod.fst).Sublist (liveIn.map Prod.fst)) ∧
                  (∀ p ∈ lBr, p ∈ liveIn) ∧
                  (if dBr then
                    Pbr.origins = [] ∧
                    ∀ (H_a : List String) (C_a : List (String × List FieldStep)),
                      HeapBalanced prog (liveIn.map Prod.fst) S e' H_a { slots := S.slots, consumed := C_a } SlotProv.bottom
                   else
                    slotStateValidJoin S S_out Sbr ∧ provSub Pbr P_out ∧
                    noConsumedIn lBr Sbr ∧ noRetInState Sbr ∧
                    HeapBalanced prog (liveIn.map Prod.fst) S e' (lBr.map Prod.fst) Sbr Pbr ∧
                    (Pbr.origins ≠ [] ∨ Pbr.hasUnknown = true) ∧
                    (∀ extra : LiveSet,
                      (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                      provIsValid ((lBr.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) Sbr Pbr) ∧
                    (∀ a, e' = .atom a -> ∀ extra : LiveSet,
                      (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                      atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a) ∧
                    (∀ a, e' = .atom a -> match a with
                      | .var vn vt => prog.needsDrop vt = true -> vn ∉ lBr.map Prod.fst
                      | _ => True))) ps infos ->
                (∀ k e' lBr dBr, (k, e', lBr, dBr) ∈ ps -> dBr = true) ->
                PairwiseRel (fun (_, br') (Sbr, Pbr) =>
                  HeapBalanced prog (liveIn.map Prod.fst) S br' H_any Sbr Pbr ∧
                  slotStateValidJoin S { slots := S.slots, consumed := C_any } Sbr ∧
                  provSub Pbr SlotProv.bottom)
                  (ps.map (fun (k, e', _, _) => (k, e')))
                  (ps.map (fun _ => ({ slots := S.slots, consumed := C_any }, SlotProv.bottom))) := by
              intro ps
              induction ps with
              | nil => intro _ _ _; exact .nil
              | cons item rest ihp =>
                rcases item with ⟨kb, eb, lb, db⟩
                intro infos hF2 hAllD
                cases hF2 with
                | cons hHead hTail =>
                  have hdb : db = true := hAllD kb eb lb db (List.Mem.head _)
                  have hInfo := hHead.2.2
                  simp only [hdb, ↓reduceIte] at hInfo
                  apply PairwiseRel.cons
                  · exact ⟨hInfo.2 H_any C_any, slotStateValidJoin_refl rfl, provSub_bottom _⟩
                  · exact ihp _ hTail (fun _ _ _ _ h => hAllD _ _ _ _ (List.Mem.tail _ h))
            have hDivIdx := pairwiseRel_to_indexed (hDivF2 proc brInfos hBrsF2 hAllBrsDiv)
            apply HeapBalanced.caseInt (proc.map (fun _ => ({ slots := S.slots, consumed := C_any }, SlotProv.bottom)))
            · exact hScrut
            · exact hPVScrut
            · exact hDivIdx.1
            · exact fun i h1 h2 => (hDivIdx.2 i h1 h2).1
            · exact fun i h1 h2 => (hDivIdx.2 i h1 h2).2
            · simp only [hDefDiv, ↓reduceIte] at hDefOk
              exact hDefOk H_any C_any
            · exact slotStateValidJoin_refl rfl
            · exact provSub_bottom _
            · intro _ _ _ h; cases h
            · intro _; rfl
            · intro _; exact ⟨(fun _ _ _ h => by cases h), (fun h => absurd rfl h)⟩
            · rfl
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
            have hSoutEq : { slots := S.slots, consumed := S_out.consumed } = S_out := by
              cases S_out with | mk sl co => dsimp only [slotStateValidJoin] at hJoinDef ⊢; rw [← hJoinDef.1]
            have hWrapF2 : ∀ (ps : List (Int × CoreExpr × LiveSet × Bool)) (infos : List (SlotState × SlotProv)) (uw : Nat),
                (∀ k e' lBr dBr, (k, e', lBr, dBr) ∈ ps -> (k, e', lBr, dBr) ∈ proc) ->
                PairwiseRel (fun (_, e', lBr, dBr) (Sbr, Pbr) =>
                  ((lBr.map Prod.fst).Sublist (liveIn.map Prod.fst)) ∧
                  (∀ p ∈ lBr, p ∈ liveIn) ∧
                  (if dBr then
                    Pbr.origins = [] ∧
                    ∀ (H_a : List String) (C_a : List (String × List FieldStep)),
                      HeapBalanced prog (liveIn.map Prod.fst) S e' H_a { slots := S.slots, consumed := C_a } SlotProv.bottom
                   else
                    slotStateValidJoin S S_out Sbr ∧ provSub Pbr P_out ∧
                    noConsumedIn lBr Sbr ∧ noRetInState Sbr ∧
                    HeapBalanced prog (liveIn.map Prod.fst) S e' (lBr.map Prod.fst) Sbr Pbr ∧
                    (Pbr.origins ≠ [] ∨ Pbr.hasUnknown = true) ∧
                    (∀ extra : LiveSet,
                      (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                      provIsValid ((lBr.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) Sbr Pbr) ∧
                    (∀ a, e' = .atom a -> ∀ extra : LiveSet,
                      (∀ n ∈ extra.map Prod.fst, n ∈ lBr.map Prod.fst) ->
                      atomNotDeadSlot ((liveIn.map Prod.fst).filter (fun n => !(extra.any (·.1 == n)))) S a) ∧
                    (∀ a, e' = .atom a -> match a with
                      | .var vn vt => prog.needsDrop vt = true -> vn ∉ lBr.map Prod.fst
                      | _ => True))) ps infos ->
                ∃ finInfos : List (SlotState × SlotProv),
                  PairwiseRel (fun (_, brFinal) (Sbr, Pbr) =>
                    HeapBalanced prog (liveIn.map Prod.fst) S brFinal (commonLive.map Prod.fst) Sbr Pbr ∧
                    slotStateValidJoin S S_out Sbr ∧ provSub Pbr P_out)
                    (wrapCaseIntBranches commonLive uw ps).1 finInfos ∧
                  (∀ o p c1, (∃ sp ∈ infos, (o, p, c1) ∈ sp.2.origins) ->
                    ∃ sp' ∈ finInfos, (o, p, c1) ∈ sp'.2.origins) ∧
                  ((∃ k e' lBr, (k, e', lBr, false) ∈ ps) ->
                    P_out.origins ≠ [] ∨ P_out.hasUnknown = true) := by
              intro ps
              induction ps with
              | nil =>
                intro infos _ _ hF2
                cases hF2 with
                | nil => exact ⟨[], .nil, (fun _ _ _ ⟨_, hm, _⟩ => by cases hm), (fun ⟨_, _, _, hm⟩ => by cases hm)⟩
              | cons item rest ihw =>
                rcases item with ⟨kb, eb, lb, db⟩
                intro infos uw hSubPs hF2
                cases hF2 with
                | cons hHead hTail =>
                  rename_i sp0 restInfos
                  rcases sp0 with ⟨Sbr, Pbr⟩
                  have hInProc := hSubPs kb eb lb db (List.Mem.head _)
                  unfold wrapCaseIntBranches; dsimp only
                  cases db with
                  | true =>
                    simp only [↓reduceIte] at hHead ⊢
                    rcases ihw restInfos uw (fun _ _ _ _ h => hSubPs _ _ _ _ (List.Mem.tail _ h)) hTail with
                      ⟨restFin, hRestF2, hRestOrig, hRestNE⟩
                    have hHB := hHead.2.2.2 (commonLive.map Prod.fst) S_out.consumed
                    rw [hSoutEq] at hHB
                    refine ⟨(S_out, SlotProv.bottom) :: restFin,
                            PairwiseRel.cons ⟨hHB, slotStateValidJoin_refl hJoinDef.1, provSub_bottom _⟩ hRestF2, ?_, ?_⟩
                    · intro o p c1 ⟨sp, hspIn, hInO⟩
                      cases hspIn with
                      | head => rw [hHead.2.2.1] at hInO; cases hInO
                      | tail _ ht =>
                        rcases hRestOrig o p c1 ⟨sp, ht, hInO⟩ with ⟨sp', hsp', hO'⟩
                        exact ⟨sp', List.Mem.tail _ hsp', hO'⟩
                    · rintro ⟨k0, e0, l0, hIn⟩
                      cases hIn with
                      | tail _ ht => exact hRestNE ⟨k0, e0, l0, ht⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hHead ⊢
                    rcases hHead.2.2 with ⟨hJoinBr, hProvBr, hWholeBr, hNoRetSbr, hHBbr, hBrNonEmpty, hProvVBr, hAtomBr, hNA⟩
                    have hLbInAll : lb ∈ allLives := by
                      dsimp only [allLives]; rw [← hNonDiv]
                      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨(kb, eb, lb, false), hInProc, rfl⟩)
                    let extra := lb.filter fun (n, _) => !(commonLive.any (·.1 == n))
                    have hNdLb : (lb.map Prod.fst).Nodup := hNd.sublist hHead.1
                    have hExtraND : LiveAllNeedsDrop prog extra := fun p hp =>
                      hAllND p (hHead.2.1 p (List.mem_filter.mp hp).1)
                    have hExtraWhole : noConsumedIn extra Sbr := fun n hn =>
                      hWholeBr n ((sublist_map_filter_fst lb _).subset hn)
                    have hW := heapBalanced_wrapDropsAtExit prog extra eb uw
                      (liveIn.map Prod.fst) (lb.map Prod.fst) S Sbr Pbr
                      hNoRetSbr hHBbr
                      (fun n hn => (sublist_map_filter_fst lb _).subset hn)
                      (hNdLb.sublist (sublist_map_filter_fst lb _))
                      hExtraND hExtraWhole
                      (fun hm => hNoRet _ (hHead.1.subset hm) ⟨uw, rfl⟩)
                      (hProvVBr extra (fun n hn => (sublist_map_filter_fst lb _).subset hn))
                      hBrNonEmpty
                      (fun a ha => by
                        refine ⟨hAtomBr a ha extra (fun n hn => (sublist_map_filter_fst lb _).subset hn), ?_⟩
                        have hNAa := hNA a ha
                        cases a with
                        | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
                        | var vn vt => intro hND hm; exact hNAa hND ((sublist_map_filter_fst lb _).subset hm))
                    rw [filter_extra_eq_common liveIn lb commonLive hNd hHead.1 hSubC (hCInAny lb hLbInAll)] at hW
                    rcases ihw restInfos (wrapDropsAtExit extra eb uw).2
                        (fun _ _ _ _ h => hSubPs _ _ _ _ (List.Mem.tail _ h)) hTail with
                      ⟨restFin, hRestF2, hRestOrig, _⟩
                    refine ⟨(Sbr, Pbr) :: restFin,
                            PairwiseRel.cons ⟨hW, hJoinBr, hProvBr⟩ hRestF2, ?_, ?_⟩
                    · intro o p c1 ⟨sp, hspIn, hInO⟩
                      cases hspIn with
                      | head => exact ⟨(Sbr, Pbr), List.Mem.head _, hInO⟩
                      | tail _ ht =>
                        rcases hRestOrig o p c1 ⟨sp, ht, hInO⟩ with ⟨sp', hsp', hO'⟩
                        exact ⟨sp', List.Mem.tail _ hsp', hO'⟩
                    · intro _; exact provSub_nonEmptyOrUnk hProvBr hBrNonEmpty
            rcases hWrapF2 proc brInfos u2 (fun _ _ _ _ h => h) hBrsF2 with ⟨finInfos, hFinF2, hFinOrig, hBrsNE⟩
            have hDefWAll := hDefWhole f' u1 hDepthDef
            rw [hDefRes] at hDefWAll; dsimp only at hDefWAll
            cases dDef with
            | true =>
              simp only [↓reduceIte] at hDefOk
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hHBD := hDefOk (commonLive.map Prod.fst) S_out.consumed
              rw [hSoutEq] at hHBD
              have hPdefNil : Pdef.origins = [] := hDefWAll.1 rfl
              have hUpper : ∀ o p cc, (o, p, cc) ∈ P_out.origins ->
                  (∃ sp ∈ finInfos, ∃ c1, (o, p, c1) ∈ sp.2.origins) ∨
                  (∃ c2, (o, p, c2) ∈ SlotProv.bottom.origins) := by
                intro o p cc hm
                rcases hUpperDef o p cc hm with ⟨sp, hsp, c1, hO⟩ | ⟨c2, hO⟩
                · rcases hFinOrig o p c1 ⟨sp, hsp, hO⟩ with ⟨sp', hsp', hO'⟩
                  exact Or.inl ⟨sp', hsp', c1, hO'⟩
                · rw [hPdefNil] at hO; cases hO
              have hSomeNonDivBr : ∃ k e' lBr, (k, e', lBr, false) ∈ proc := by
                have hMemFirst : firstL ∈ (proc.filterMap fun (_, _, l, d) => if d then none else some l) ++ [] := by
                  have hE : (if true then ([] : List LiveSet) else [lDef]) = [] := rfl
                  rw [← hE, hNonDiv]; exact List.Mem.head _
                rw [List.append_nil] at hMemFirst
                rcases List.mem_filterMap.mp hMemFirst with ⟨⟨k, e', lBr, dBr⟩, hInP, hSome⟩
                cases dBr with
                | true => simp at hSome
                | false => exact ⟨k, e', lBr, hInP⟩
              have hFinIdx := pairwiseRel_to_indexed hFinF2
              exact ⟨.caseInt finInfos hScrut hPVScrut hFinIdx.1 (fun i h1 h2 => (hFinIdx.2 i h1 h2).1)
                       (fun i h1 h2 => (hFinIdx.2 i h1 h2).2) hHBD (slotStateValidJoin_refl hJoinDef.1)
                       (provSub_bottom _) hUpper hNCOut hNBOut hNormOut,
                     hNoRetSout, hNoRetPout, hBrsNE hSomeNonDivBr⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hDefOk ⊢
              rcases hDefOk with ⟨hDef_HB, hNoRetSdef, _, hDefNonEmpty⟩
              have hLDefInAll : lDef ∈ allLives := by
                dsimp only [allLives]; rw [← hNonDiv]
                exact List.mem_append_right _ (by simp)
              let extra := lDef.filter fun (n, _) => !(commonLive.any (·.1 == n))
              let u3 := (wrapCaseIntBranches commonLive u2 proc).2
              have hNdDef : (lDef.map Prod.fst).Nodup := hNd.sublist hSubDef
              have hDefW0 := hDefWAll.2 rfl
              have hExtraDefND : LiveAllNeedsDrop prog extra := fun p hp =>
                hAllND p (hMemDef p (List.mem_filter.mp hp).1)
              have hExtraDefWhole : noConsumedIn extra Sdef := fun n hn =>
                hDefW0.1 n ((sublist_map_filter_fst lDef _).subset hn)
              have hW := heapBalanced_wrapDropsAtExit prog extra def' u3
                (liveIn.map Prod.fst) (lDef.map Prod.fst) S Sdef Pdef
                hNoRetSdef hDef_HB
                (fun n hn => (sublist_map_filter_fst lDef _).subset hn)
                (hNdDef.sublist (sublist_map_filter_fst lDef _))
                hExtraDefND hExtraDefWhole
                (fun hm => hNoRet _ (hSubDef.subset hm) ⟨u3, rfl⟩)
                (hDefW0.2.1 extra (fun n hn => (sublist_map_filter_fst lDef _).subset hn))
                hDefNonEmpty
                (fun a ha => by
                  refine ⟨hDefW0.2.2 a ha extra (fun n hn => (sublist_map_filter_fst lDef _).subset hn), ?_⟩
                  have hNA := insertDropsExpr_atom_not_in_liveOut f' prog liveIn u1 defBr hDepthDef
                    (by rw [hDefRes]) a (by rw [hDefRes]; exact ha)
                  rw [hDefRes] at hNA; dsimp only at hNA
                  cases a with
                  | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
                  | var vn vt => intro hND hm; exact hNA hND ((sublist_map_filter_fst lDef _).subset hm))
              rw [filter_extra_eq_common liveIn lDef commonLive hNd hSubDef hSubC (hCInAny lDef hLDefInAll)] at hW
              have hUpper : ∀ o p cc, (o, p, cc) ∈ P_out.origins ->
                  (∃ sp ∈ finInfos, ∃ c1, (o, p, c1) ∈ sp.2.origins) ∨
                  (∃ c2, (o, p, c2) ∈ Pdef.origins) := by
                intro o p cc hm
                rcases hUpperDef o p cc hm with ⟨sp, hsp, c1, hO⟩ | ⟨c2, hO⟩
                · rcases hFinOrig o p c1 ⟨sp, hsp, hO⟩ with ⟨sp', hsp', hO'⟩
                  exact Or.inl ⟨sp', hsp', c1, hO'⟩
                · exact Or.inr ⟨c2, hO⟩
              have hFinIdx := pairwiseRel_to_indexed hFinF2
              exact ⟨.caseInt finInfos hScrut hPVScrut hFinIdx.1 (fun i h1 h2 => (hFinIdx.2 i h1 h2).1)
                       (fun i h1 h2 => (hFinIdx.2 i h1 h2).2) hW hJoinDef hProvDef hUpper hNCOut hNBOut hNormOut,
                     hNoRetSout, hNoRetPout, provSub_nonEmptyOrUnk hProvDef hDefNonEmpty⟩

/-- **Function-Level Zero-Leak, Zero-Double-Free & Zero-Dangling-Borrow-Return Soundness
    (`insertFnDrops_zero_leak_zero_double_free`):**
    For every affine-valid user function `fn` starting from `SlotState.empty` whose exit-live
    parameters carry no partially-consumed child fields (`noConsumedIn rem S_out`) and whose
    return value carries zero local-owned borrow origins (`P_out.origins = []`, permitting
    caller-owned borrow params with `P_out.hasUnknown = true` while forbidding returning borrows
    of dropped params/locals!), `(insertFnDrops prog fn).body` starts with all drop-requiring
    parameters live (in reverse lexical order, `C2-S1-5`) and exits EVERY path with empty heap `[]`,
    empty lexical slots `[]`, and empty local-borrow origins (`origins = []`)! -/
theorem insertFnDrops_zero_leak_zero_double_free (prog : CoreProgram) (fn : CoreFn)
    (S_out : SlotState) (P_out : SlotProv)
    (hUser : fn.isCompilerGenerated = false)
    (hDepth : exprDepth fn.body ≤ 8192)
    (hNd : ((fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ (fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notRetName n)
    (hNoPartial : noConsumedIn (insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.1 S_out)
    (hNoLocalRet : P_out.origins = [])
    (hAff : AffineValid prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse SlotState.empty fn.body S_out P_out) :
    HeapBalanced prog (((fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse).map Prod.fst) SlotState.empty
      (insertFnDrops prog fn).body [] { slots := [], consumed := S_out.consumed }
      (if (insertDropsExpr 8192 prog (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.2.1
       then SlotProv.bottom else P_out) := by
  unfold insertFnDrops
  simp only [hUser, Bool.false_eq_true, ↓reduceIte]
  let initLive := (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse
  have hNdRev : (initLive.map Prod.fst).Nodup := by
    dsimp only [initLive]; rw [List.map_reverse]; exact nodup_reverse hNd
  have hNoRetRev : ∀ n ∈ initLive.map Prod.fst, notRetName n := by
    intro n hn; dsimp only [initLive] at hn; rw [List.map_reverse, List.mem_reverse] at hn
    exact hNoRet n hn
  have hAllND : LiveAllNeedsDrop prog initLive := fun p hp =>
    (List.mem_filter.mp (List.mem_reverse.mp hp)).2
  have hNoRetEmpty : noRetInState SlotState.empty := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hBody := insertDropsExpr_heap_balanced 8192 prog initLive SlotState.empty 0 fn.body S_out P_out
    hDepth hNdRev hNoRetRev hAllND hNoRetEmpty hAff
  have hSub := insertDropsExpr_liveOut_sublist 8192 prog initLive 0 fn.body
  have hMem := insertDropsExpr_liveOut_mem 8192 prog initLive 0 fn.body
  cases hRes : insertDropsExpr 8192 prog initLive 0 fn.body with
  | mk b1 rest =>
    rcases rest with ⟨rem, div, u1⟩
    rw [hRes] at hBody hSub hMem hNoPartial; dsimp only at hBody hSub hMem hNoPartial ⊢
    cases div with
    | true =>
      simp only [↓reduceIte] at hBody ⊢
      exact hBody [] S_out.consumed
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hBody ⊢
      rcases hBody with ⟨hBody_HB, hNoRetSout, _, hBNonEmpty⟩
      have hSoutEq : S_out = { slots := [], consumed := S_out.consumed } := by
        have hSl := heapBalanced_slots_eq hBody_HB
        cases S_out with | mk sl co => dsimp only [SlotState.empty] at hSl ⊢; rw [hSl]
      have hW := heapBalanced_wrapDropsAtExit prog rem b1 u1
        (initLive.map Prod.fst) (rem.map Prod.fst) SlotState.empty S_out P_out
        hNoRetSout hBody_HB
        (fun _ h => h)
        (hNdRev.sublist hSub)
        (fun p hp => hAllND p (hMem p hp))
        hNoPartial
        (fun hm => hNoRetRev _ (hSub.subset hm) ⟨u1, rfl⟩)
        (fun _ _ _ h => by rw [hNoLocalRet] at h; cases h)
        hBNonEmpty
        (fun a ha => by
          refine ⟨?_, ?_⟩
          · cases a with
            | var _ _ => intro c hc; cases hc
            | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
          · have hNA := insertDropsExpr_atom_not_in_liveOut 8192 prog initLive 0 fn.body hDepth
              (by rw [hRes]) a (by rw [hRes]; exact ha)
            rw [hRes] at hNA; exact hNA)
      have hEmpty : (rem.map Prod.fst).filter (fun n => !(rem.any (·.1 == n))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨xn, xt⟩, hIn, rfl⟩
        have : rem.any (·.1 == xn) = true := List.any_eq_true.mpr ⟨(xn, xt), hIn, beq_self_eq_true _⟩
        simp [this]
      rw [hEmpty, hSoutEq] at hW
      exact hW

/-- **Closure-Level Zero-Leak, Zero-Double-Free & Zero-Dangling-Borrow-Return Soundness
    (`insertCloDrops_zero_leak_zero_double_free`):**
    For every affine-valid closure body `clo` with `P_out.origins = []`,
    `(insertCloDrops prog clo).body` starts with its owned call parameters (`SlotState.empty`,
    newest-first for reverse lexical drop order, `C2-S1-5`) and exits EVERY path with empty heap `[]`,
    empty lexical slots `[]`, and empty local-borrow origins! -/
theorem insertCloDrops_zero_leak_zero_double_free (prog : CoreProgram) (clo : CoreClosureFn)
    (S_out : SlotState) (P_out : SlotProv)
    (hDepth : exprDepth clo.body ≤ 8192)
    (hNd : ((clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst).Nodup)
    (hNoRet : ∀ n ∈ (clo.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst, notRetName n)
    (hNoPartial : noConsumedIn (insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 clo.body).2.1 S_out)
    (hNoLocalRet : P_out.origins = [])
    (hAff : AffineValid prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse SlotState.empty clo.body S_out P_out) :
    HeapBalanced prog (((clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse).map Prod.fst) SlotState.empty
      (insertCloDrops prog clo).body [] { slots := [], consumed := S_out.consumed }
      (if (insertDropsExpr 8192 prog (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 clo.body).2.2.1
       then SlotProv.bottom else P_out) := by
  unfold insertCloDrops
  dsimp only
  let initLive := (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse
  have hNdRev : (initLive.map Prod.fst).Nodup := by
    dsimp only [initLive]; rw [List.map_reverse]; exact nodup_reverse hNd
  have hNoRetRev : ∀ n ∈ initLive.map Prod.fst, notRetName n := by
    intro n hn; dsimp only [initLive] at hn; rw [List.map_reverse, List.mem_reverse] at hn
    exact hNoRet n hn
  have hAllND : LiveAllNeedsDrop prog initLive := fun p hp =>
    (List.mem_filter.mp (List.mem_reverse.mp hp)).2
  have hNoRetEmpty : noRetInState SlotState.empty := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hBody := insertDropsExpr_heap_balanced 8192 prog initLive SlotState.empty 0 clo.body S_out P_out
    hDepth hNdRev hNoRetRev hAllND hNoRetEmpty hAff
  have hSub := insertDropsExpr_liveOut_sublist 8192 prog initLive 0 clo.body
  have hMem := insertDropsExpr_liveOut_mem 8192 prog initLive 0 clo.body
  cases hRes : insertDropsExpr 8192 prog initLive 0 clo.body with
  | mk b1 rest =>
    rcases rest with ⟨rem, div, u1⟩
    rw [hRes] at hBody hSub hMem hNoPartial; dsimp only at hBody hSub hMem hNoPartial ⊢
    cases div with
    | true =>
      simp only [↓reduceIte] at hBody ⊢
      exact hBody [] S_out.consumed
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hBody ⊢
      rcases hBody with ⟨hBody_HB, hNoRetSout, _, hBNonEmpty⟩
      have hSoutEq : S_out = { slots := [], consumed := S_out.consumed } := by
        have hSl := heapBalanced_slots_eq hBody_HB
        cases S_out with | mk sl co => dsimp only [SlotState.empty] at hSl ⊢; rw [hSl]
      have hW := heapBalanced_wrapDropsAtExit prog rem b1 u1
        (initLive.map Prod.fst) (rem.map Prod.fst) SlotState.empty S_out P_out
        hNoRetSout hBody_HB
        (fun _ h => h)
        (hNdRev.sublist hSub)
        (fun p hp => hAllND p (hMem p hp))
        hNoPartial
        (fun hm => hNoRetRev _ (hSub.subset hm) ⟨u1, rfl⟩)
        (fun _ _ _ h => by rw [hNoLocalRet] at h; cases h)
        hBNonEmpty
        (fun a ha => by
          refine ⟨?_, ?_⟩
          · cases a with
            | var _ _ => intro c hc; cases hc
            | intLit _ | int32Lit _ | uint32Lit _ | uint64Lit _ | byteLit _ | floatLit _ | float32Lit _ | boolLit _ | charLit _ | unitLit => trivial
          · have hNA := insertDropsExpr_atom_not_in_liveOut 8192 prog initLive 0 clo.body hDepth
              (by rw [hRes]) a (by rw [hRes]; exact ha)
            rw [hRes] at hNA; exact hNA)
      have hEmpty : (rem.map Prod.fst).filter (fun n => !(rem.any (·.1 == n))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨xn, xt⟩, hIn, rfl⟩
        have : rem.any (·.1 == xn) = true := List.any_eq_true.mpr ⟨(xn, xt), hIn, beq_self_eq_true _⟩
        simp [this]
      rw [hEmpty, hSoutEq] at hW
      exact hW

/-! ### 6. Fail-Closed Depth Guard Soundness, Non-Vacuity Witnesses, & 35 Formal Falsification Theorems -/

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
    | .callForeign _ _ _ | .primCall _ _ _ | .makeClosure _ _ _ | .callClosure _ _ _ | .makeTuple _ _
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

/-- **Non-Vacuity Witness 1 (`C2-1-3`, `C2-1-4`, `REG2-1`, `REG2B-1..3`, `REG3B-1..2`, `REG4-1..2`):**
    Proves that a realistic `Lower.lean`-style multi-field record destructuring function
    (projecting disjoint sibling fields `.record 0` and `.record 1` into `.borrow .string`,
    `.takeOwned` on field 0, `.dropVal` on field 1, `.freeShallow` on the owned record container)
    satisfies provenance-tracking `AffineValid` starting from `SlotState.empty` AND produces a
    zero-leak, zero-double-free, zero-UAF, zero-dangling-return `HeapBalanced` body exiting with
    `H_out = []`, `slots = []`, `P_out = SlotProv.opaque`! -/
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
      { slots := []
      , consumed := [("u_u_0", [.record 1]), ("u_u_0", [.record 0])] }
    AffineValid prog [("u_u_0", .record "User")] SlotState.empty body sEnd SlotProv.opaque ∧
    HeapBalanced prog ["u_u_0"] SlotState.empty (insertFnDrops prog fn).body [] sEnd SlotProv.opaque := by
  intro recInfo body fn prog sEnd
  let sMidEnd : SlotState :=
    { slots :=
        [ { slotName := "_om_1", rootOwner := "u_u_0", path := [.record 1], canConsume := true }
        , { slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true } ]
    , consumed := [("u_u_0", [.record 1]), ("u_u_0", [.record 0])] }
  let sMidRf : SlotState :=
    { slots := [{ slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true }]
    , consumed := [("u_u_0", [.record 1]), ("u_u_0", [.record 0])] }
  have hAff : AffineValid prog [("u_u_0", .record "User")] SlotState.empty body sEnd SlotProv.opaque := by
    refine ⟨SlotState.empty, { origins := [("u_u_0", [.record 0], true)], hasUnknown := false }, sMidRf,
      ⟨⟨⟨(fun _ h => by cases h), fun _ => List.Mem.head _⟩,
        by simp [resolveSlotTargets, SlotState.empty]⟩,
       rfl, by simp [projProv, projFieldIsDeclaredBorrow, storedSlotsOf, resolveSlotTargets, normalizeProv, Atom.ty, Ty.unborrow, Ty.isBorrow, prog, recInfo, SlotState.empty]⟩,
      rfl, (fun _ => rfl), ?_⟩
    intro f0 u0 hD0; dsimp only; intro _
    have hF0 : ∃ f0', f0 = f0' + 1 := by
      cases f0 with | zero => simp [exprDepth] at hD0 | succ k => exact ⟨k, rfl⟩
    rcases hF0 with ⟨f0', rfl⟩
    have hR0 : insertDropsExpr (f0' + 1) prog [("u_u_0", .record "User")] u0
        (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string)) =
        (.recordProj (.var "u_u_0" (.record "User")) "User" 0 (.borrow .string),
         [("u_u_0", .record "User")], false, u0) := rfl
    simp only [hR0, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
               Bool.false_eq_true, ↓reduceIte, bindSlotProv, normalizeProv,
               Ty.isBorrow, SlotState.empty]
    refine ⟨(fun _ => ⟨by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩),
            notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
    · let s1 : SlotState :=
        { slots := [{ slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true }]
        , consumed := [] }
      refine ⟨s1, { origins := [("u_u_0", [.record 1], true)], hasUnknown := false }, sMidEnd,
        ⟨⟨⟨by intro c hc heq; simp at hc; subst hc; simp at heq,
           fun _ => List.Mem.head _⟩,
          by simp [resolveSlotTargets]⟩,
         rfl, by simp [projProv, projFieldIsDeclaredBorrow, storedSlotsOf, resolveSlotTargets, normalizeProv, Atom.ty, Ty.unborrow, Ty.isBorrow, prog, recInfo]⟩,
        rfl, (fun _ => rfl), ?_⟩
      intro f1 u1 hD1; dsimp only; intro _
      have hF1 : ∃ f1', f1 = f1' + 1 := by
        cases f1 with | zero => simp [exprDepth] at hD1 | succ k => exact ⟨k, rfl⟩
      rcases hF1 with ⟨f1', rfl⟩
      have hR1 : insertDropsExpr (f1' + 1) prog [("u_u_0", .record "User")] u1
          (.recordProj (.var "u_u_0" (.record "User")) "User" 1 (.borrow .string)) =
          (.recordProj (.var "u_u_0" (.record "User")) "User" 1 (.borrow .string),
           [("u_u_0", .record "User")], false, u1) := rfl
      simp only [hR1, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                 Bool.false_eq_true, ↓reduceIte, bindSlotProv, normalizeProv,
                 Ty.isBorrow]
      refine ⟨(fun _ => ⟨by simp, by intro c hc; simp [s1] at hc; subst hc; decide, (fun _ h => by cases h)⟩),
              notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
      · let s2 : SlotState :=
          { slots :=
              [ { slotName := "_om_1", rootOwner := "u_u_0", path := [.record 1], canConsume := true }
              , { slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true } ]
          , consumed := [("u_u_0", [.record 0])] }
        refine ⟨s2, SlotProv.opaque, sMidEnd, ⟨Or.inr ⟨rfl, by simp,
          ⟨{ slotName := "_rf_0", rootOwner := "u_u_0", path := [.record 0], canConsume := true },
           by simp [s1], rfl, rfl, by decide,
           (fun c' hc' hEq => by simp [s1] at hc'; rcases hc' with rfl | rfl; simp at hEq; rfl),
           by simp [consumeAtomUncond, removeLive], rfl⟩⟩, rfl⟩,
          rfl, (fun h => by cases h), ?_⟩
        intro f2 u2 hD2; dsimp only; intro _
        have hF2 : ∃ f2', f2 = f2' + 1 := by
          cases f2 with | zero => simp [exprDepth] at hD2 | succ k => exact ⟨k, rfl⟩
        rcases hF2 with ⟨f2', rfl⟩
        have hR2 : insertDropsExpr (f2' + 1) prog [("u_u_0", .record "User")] u2
            (.takeOwned (.var "_rf_0" (.borrow .string)) .string) =
            (.takeOwned (.var "_rf_0" (.borrow .string)) .string,
             [("u_u_0", .record "User")], false, u2) := rfl
        simp only [hR2, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte,
                   bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go]
        refine ⟨(fun _ => ⟨by simp, by intro c hc; simp [s2] at hc; rcases hc with rfl | rfl <;> decide,
                           by intro cp hcp; simp [s2] at hcp; subst hcp; decide⟩),
                notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
        · refine ⟨sMidEnd, SlotProv.opaque, sMidEnd, ⟨Or.inr ⟨rfl, by simp,
            ⟨{ slotName := "_om_1", rootOwner := "u_u_0", path := [.record 1], canConsume := true },
             by simp [s2], rfl, rfl, by decide,
             (fun c' hc' hEq => by simp [s2] at hc'; rcases hc' with rfl | rfl; rfl; simp at hEq),
             by simp [consumeAtomUncond, removeLive], rfl⟩⟩, rfl⟩,
            rfl, (fun h => by cases h), ?_⟩
          intro f3 u3 hD3; dsimp only; intro _
          have hF3 : ∃ f3', f3 = f3' + 1 := by
            cases f3 with | zero => simp [exprDepth] at hD3 | succ k => exact ⟨k, rfl⟩
          rcases hF3 with ⟨f3', rfl⟩
          have hR3 : insertDropsExpr (f3' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u3
              (.dropVal (.var "_om_1" (.borrow .string)) .string) =
              (.dropVal (.var "_om_1" (.borrow .string)) .string,
               [("u_n_2", .string), ("u_u_0", .record "User")], false, u3) := rfl
          simp only [hR3, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                     Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow,
                     tyCanCarryBorrowCore, tyCanCarryBorrowCore.go]
          refine ⟨(fun h => by rcases h with h | h <;> cases h),
                  notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
          · refine ⟨sMidEnd, SlotProv.opaque, sMidEnd, ⟨⟨rfl, by simp, by simp [consumeAtomUncond, removeLive]⟩, rfl, rfl⟩,
              rfl, (fun h => by cases h), ?_⟩
            intro f4 u4 hD4; dsimp only; intro _
            have hF4 : ∃ f4', f4 = f4' + 1 := by
              cases f4 with | zero => simp [exprDepth] at hD4 | succ k => exact ⟨k, rfl⟩
            rcases hF4 with ⟨f4', rfl⟩
            have hR4 : insertDropsExpr (f4' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u4
                (.freeShallow (.var "u_u_0" (.record "User"))) =
                (.freeShallow (.var "u_u_0" (.record "User")),
                 [("u_n_2", .string)], false, u4) := rfl
            simp only [hR4, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                       Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow,
                       tyCanCarryBorrowCore, tyCanCarryBorrowCore.go]
            refine ⟨(fun h => by rcases h with h | h <;> cases h),
                    notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
            · refine ⟨⟨by intro c hc heq; simp [sMidEnd] at hc; rcases hc with rfl | rfl <;> simp at heq,
                       by intro o p cc hm; simp [borrowProv, resolveSlotTargets, storedSlotsOf, sMidEnd] at hm
                          rcases hm with ⟨rfl, rfl, rfl⟩; decide,
                       by simp [consumeAtom, removeLive, CoreProgram.needsDrop, tyNeedsDrop,
                                tyNeedsDrop.go, noConsumedFields, sMidEnd]⟩,
                      rfl, rfl, by intro _; rfl⟩
            · intro _ _ hAny
              rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
              have hpIn := insertDropsExpr_liveOut_mem (f4' + 1) prog [("u_n_2", .string)] u4 _ p hp
              simp at hpIn; subst hpIn; simp at hpEq
          · intro _ _ hAny
            rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
            have hpIn := insertDropsExpr_liveOut_mem (f3' + 1) prog [("u_n_2", .string), ("u_u_0", .record "User")] u3 _ p hp
            simp at hpIn; rcases hpIn with rfl | rfl <;> simp at hpEq
        · intro _ _ _
          refine ⟨trivial, by intro p hp; simp [sMidEnd] at hp, (fun _ _ _ h => by cases h), ?_⟩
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
  have hMain := insertFnDrops_zero_leak_zero_double_free prog fn sEnd SlotProv.opaque rfl (by decide) (by decide)
    (by
      intro n hn
      simp [prog, fn, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go] at hn
      rcases hn with ⟨_, ⟨rfl, _⟩, _⟩
      exact notRetName_of_ne_ret_prefix (by decide))
    (by
      have hRemNil : (insertDropsExpr 8192 prog
          (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.1 = [] := by decide
      intro n hn; rw [hRemNil] at hn; cases hn)
    rfl
    hAff
  have hDivFalse : (insertDropsExpr 8192 prog
      (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.2.1 = false := by decide
  rw [hDivFalse] at hMain
  exact ⟨hAff, hMain⟩

/-- **Non-Vacuity Witness 2 (`REG4-1`, `REG4-2`, `REG5-1`):** Proves that returning a caller-owned
    borrow parameter (`r : &String`, provenance `{ origins := [], hasUnknown := true }`) across a
    non-atom `letVal` that triggers `wrapDropsAtExit_nonAtom` (dropping an unused owned parameter
    `u : User` via `_ret_0`) STILL satisfies `AffineValid` and
    `insertFnDrops_zero_leak_zero_double_free`! -/
theorem affineValid_caller_borrow_return_non_vacuity_witness :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let body : CoreExpr :=
      .letVal "_t" .int (.atom (.intLit 1)) (.atom (.var "r" (.borrow .string)))
    let fn : CoreFn :=
      { name := "keepBorrow", params := [("r", .borrow .string), ("u", .record "User")]
      , retTy := .borrow .string, body := body, isCompilerGenerated := false }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "WitnessBorrowRet", exports := ["keepBorrow"]
      , adts := [], records := [recInfo], foreigns := [], functions := [fn], closures := [] }
    let pRet : SlotProv := { origins := [], hasUnknown := true }
    AffineValid prog [("u", .record "User")] SlotState.empty body SlotState.empty pRet ∧
    HeapBalanced prog ["u"] SlotState.empty (insertFnDrops prog fn).body [] SlotState.empty pRet := by
  intro recInfo body fn prog pRet
  have hAff : AffineValid prog [("u", .record "User")] SlotState.empty body SlotState.empty pRet := by
    refine ⟨SlotState.empty, SlotProv.opaque, SlotState.empty,
      ⟨⟨trivial, (fun _ _ _ h => by simp [borrowProv, resolveSlotTargets] at h), rfl⟩, rfl, rfl, trivial⟩,
      rfl, (fun h => by cases h), ?_⟩
    intro f0 u0 hD0; dsimp only; intro _
    have hF0 : ∃ f0', f0 = f0' + 1 := by
      cases f0 with | zero => simp [exprDepth] at hD0 | succ k => exact ⟨k, rfl⟩
    rcases hF0 with ⟨f0', rfl⟩
    have hR0 : insertDropsExpr (f0' + 1) prog [("u", .record "User")] u0 (.atom (.intLit 1)) =
        (.atom (.intLit 1), [("u", .record "User")], false, u0) := rfl
    simp only [hR0, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
               Bool.false_eq_true, ↓reduceIte, bindSlotProv, Ty.isBorrow,
               tyCanCarryBorrowCore, tyCanCarryBorrowCore.go]
    refine ⟨(fun h => by rcases h with h | h <;> cases h),
            notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
    · refine ⟨⟨(fun _ h => by cases h),
               (fun _ _ _ h => by simp [borrowProv, resolveSlotTargets, SlotState.empty] at h),
               by simp [consumeAtom, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go]⟩,
              rfl, by simp [pRet, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                            normalizeProv, SlotState.empty, Atom.ty, Ty.isBorrow],
              fun hm => by simp at hm⟩
    · intro _ _ hAny
      rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
      have hpIn := insertDropsExpr_liveOut_mem (f0' + 1) prog [("u", .record "User")] u0 _ p hp
      simp at hpIn; subst hpIn; simp at hpEq
  have hMain := insertFnDrops_zero_leak_zero_double_free prog fn SlotState.empty pRet rfl (by decide) (by decide)
    (by
      intro n hn
      simp [prog, fn, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go] at hn
      rcases hn with ⟨_, ⟨rfl, _⟩, _⟩
      exact notRetName_of_ne_ret_prefix (by decide))
    (by intro n _ p hp; cases hp)
    rfl
    hAff
  have hDivFalse : (insertDropsExpr 8192 prog
      (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.2.1 = false := by decide
  rw [hDivFalse] at hMain
  exact ⟨hAff, hMain⟩

/-- **Falsification Theorem 1 (`REG2-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    double-dropping a projected `.borrow` field slot (`_om_1` dropped twice) for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u_u_0"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hRest1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u_u_0" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hRest1
    cases hRest1 with
    | letVal hD1 _ _ hRest2 =>
      cases hD1 with
      | dropVal hC1 =>
        rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hRest2
          cases hRest2 with
          | letVal hD2 _ _ _ =>
            cases hD2 with
            | dropVal hC2 =>
              rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _, _⟩⟩
              · cases hNB
              · simp at hIn2; subst hIn2; exact absurd hVal2 (by decide)

/-- **Falsification Theorem 2 (`REG2-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    dropping a caller-owned `&String` borrow parameter (`SlotState.empty`) for ANY exit state. -/
theorem heapBalanced_rejects_drop_borrow_param :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadBorrowDrop", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    ¬ ∃ H_out S_out P_out, HeapBalanced prog [] SlotState.empty (.dropVal (.var "r" (.borrow .string)) .string) H_out S_out P_out := by
  intro prog ⟨H_out, S_out, P_out, hHB⟩
  cases hHB with
  | dropVal hC =>
    rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hIn, _, _, _, _, _, _⟩⟩
    · cases hNB
    · cases hIn

/-- **Falsification Theorem 3 (`REG2-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    use-after-free dropping a projected `.borrow` slot AFTER `.freeShallow` for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u_u_0"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hRest1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u_u_0" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hRest1
    cases hRest1 with
    | letVal hFS _ _ hRest2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, _, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hRest2
        cases hRest2 with
        | dropVal hD =>
          rcases hD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hIn, _, _, hVal, _, _, _⟩⟩
          · cases hNB
          · simp at hIn; subst hIn; exact absurd hVal (by decide)

/-- **Falsification Theorem 4 (`REG2B-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    shadowing a live owned handle `"x" ∈ H` with a `.borrow` projection for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["x", "u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP hFresh _ _ =>
    cases hP
    exact (hFresh (Or.inr rfl)).1 (List.Mem.head _)

/-- **Falsification Theorem 5 (`REG2B-2`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    aliased double-free via two `.borrow` projections of the same field for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ _ hR2 =>
      cases hP2
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv,
                 Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp at hEq1
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR3
              cases hR3 with
              | letVal hD2 _ _ _ =>
                cases hD2 with
                | dropVal hC2 =>
                  rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _, _⟩⟩
                  · cases hNB
                  · simp at hIn2
                    rcases hIn2 with rfl | rfl <;> exact absurd hVal2 (by decide)

/-- **Falsification Theorem 6 (`REG2B-2`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    re-projecting an already-dropped field for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD1 _ _ hR2 =>
      cases hD1 with
      | dropVal hC1 =>
        rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | letVal hP2 _ _ _ =>
            cases hP2 with
            | recordProj hPF =>
              have hNoOv := hPF.2 "u" [] true (by simp [resolveSlotTargets]) [.record 0] (List.Mem.head _)
              exact absurd hNoOv (by decide)

/-- **Falsification Theorem 7 (`REG2B-3`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    dropping a nested child slot AFTER dropping its parent slot for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["o"] SlotState.empty badBody H_out S_out P_out := by
  intro outerRec innerRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF1 : projFieldIsDeclaredBorrow prog (.var "o" (.record "Outer")) (some "Outer") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF1, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ _ hR2 =>
      cases hP2
      have hF2 : projFieldIsDeclaredBorrow prog (.var "_p1" (.borrow (.record "Inner"))) (some "Inner") (.record 0) = false := rfl
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF2, storedSlotsOf, resolveSlotTargets, normalizeProv,
                 Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp at hEq1
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR3
              cases hR3 with
              | letVal hD2 _ _ _ =>
                cases hD2 with
                | dropVal hC2 =>
                  rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _, _⟩⟩
                  · cases hNB
                  · simp at hIn2
                    rcases hIn2 with rfl | rfl <;> exact absurd hVal2 (by decide)

/-- **Falsification Theorem 8 (`REG2B-3` dual, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    dropping a nested parent slot AFTER its child slot was dropped for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["o"] SlotState.empty badBody H_out S_out P_out := by
  intro outerRec innerRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF1 : projFieldIsDeclaredBorrow prog (.var "o" (.record "Outer")) (some "Outer") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF1, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ _ hR2 =>
      cases hP2
      have hF2 : projFieldIsDeclaredBorrow prog (.var "_p1" (.borrow (.record "Inner"))) (some "Inner") (.record 0) = false := rfl
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF2, storedSlotsOf, resolveSlotTargets, normalizeProv,
                 Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR3
              cases hR3 with
              | letVal hD2 _ _ _ =>
                cases hD2 with
                | dropVal hC2 =>
                  rcases hC2 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c2, hIn2, _, _, hVal2, _, _, _⟩⟩
                  · cases hNB
                  · simp at hIn2
                    rcases hIn2 with rfl | rfl <;> exact absurd hVal2 (by decide)
            · simp at hEq1

/-- **Falsification Theorem 9 (`REG2B-3` root-owner dual, `REG4-3`):** `HeapBalanced` mathematically
    REFUTES deep-dropping an owned container `u` AFTER a projected field was dropped for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD1 _ _ hR2 =>
      cases hD1 with
      | dropVal hC1 =>
        rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | dropVal hD2 =>
            rcases hD2 with ⟨_, _, hWhole, _, _⟩ | ⟨hB, _, _⟩
            · exact hWhole [.record 0] (List.Mem.head _)
            · cases hB

/-- **Falsification Theorem 10 (`REG3B-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    shadowing a live `.borrow` slot `"s"` with `.borrowVal` for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u", "other"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hBV hFresh2 _ _ =>
      cases hBV
      exact ((hFresh2 (Or.inr rfl)).2.1 _ (List.Mem.head _)).1 rfl

/-- **Falsification Theorem 11 (`REG3B-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    shadowing a live `.borrow` slot `"s"` with another projection for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u", "other"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 hFresh2 _ _ =>
      cases hP2
      exact ((hFresh2 (Or.inr rfl)).2.1 _ (List.Mem.head _)).1 rfl

/-- **Falsification Theorem 12 (`REG3B-2`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    UAF cloning a `.borrow` slot AFTER it was dropped for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | letVal hCl _ _ _ =>
            cases hCl with
            | cloneVal hW =>
              exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 13 (`REG3B-2`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    UAF cloning a parent `.borrow` slot AFTER its child slot was dropped for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["o"] SlotState.empty badBody H_out S_out P_out := by
  intro outerRec innerRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP1 _ _ hR1 =>
    cases hP1
    have hF1 : projFieldIsDeclaredBorrow prog (.var "o" (.record "Outer")) (some "Outer") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF1, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP2 _ _ hR2 =>
      cases hP2
      have hF2 : projFieldIsDeclaredBorrow prog (.var "_p1" (.borrow (.record "Inner"))) (some "Inner") (.record 0) = false := rfl
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF2, storedSlotsOf, resolveSlotTargets, normalizeProv,
                 Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD1 _ _ hR3 =>
        cases hD1 with
        | dropVal hC1 =>
          rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hEq1, _, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn1
            rcases hIn1 with rfl | rfl
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR3
              cases hR3 with
              | letVal hCl _ _ _ =>
                cases hCl with
                | cloneVal hW =>
                  exact absurd (hW.1 _ (List.Mem.tail _ (List.Mem.head _)) rfl) (by decide)
            · simp at hEq1

/-- **Falsification Theorem 14 (`REG3B-2`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    UAF cloning a `.borrow` slot AFTER `.freeShallow` of its owner for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hFS _ _ hR2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, _, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
        cases hR2 with
        | cloneVal hW =>
          exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 15 (`REG3B-2`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    reading an already-consumed field via a non-borrow `.recordProj` for ANY exit state. -/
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
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | letVal hP2 _ _ _ =>
            cases hP2 with
            | recordProj hPF =>
              have hNoOv := hPF.2 "u" [] true (by simp [resolveSlotTargets]) [.record 0] (List.Mem.head _)
              exact absurd hNoOv (by decide)

/-- **Falsification Theorem 16 (`REG3B-1`, `REG4-3`):** `HeapBalanced` mathematically REFUTES
    resurrecting a dead `.borrow` slot `"_s"` by re-allocating `"u"` for ANY exit state. -/
theorem heapBalanced_rejects_owner_name_resurrection :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadResurrect", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_s" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
          (.letVal "s0" .string (.stringLit "fresh")
            (.letVal "u" (.record "User") (.makeRecord "User" [.var "s0" .string] (.record "User"))
              (.cloneVal (.var "_s" (.borrow .string)) .string))))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hFS _ _ hR2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, _, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
        cases hR2 with
        | letVal hLit _ _ hR3 =>
          cases hLit
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte,
                     bindSlotProv, Ty.isBorrow] at hR3
          cases hR3 with
          | letVal hMk hFreshU _ _ =>
            cases hMk
            exact ((hFreshU (Or.inl rfl)).2.1 _ (List.Mem.head _)).2 rfl

/-- **Falsification Theorem 17 (`REG4-1`):** `HeapBalanced` mathematically REFUTES the
    `insertFnDrops` output of `badFn(u: User) -> &String = u.name` (dangling non-atom borrow
    return via `wrapDropsAtExit` `_ret_0` after dropping `u`!) for ANY exit state. -/
theorem heapBalanced_rejects_dangling_nonAtom_borrow_return :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let badFn : CoreFn :=
      { name := "dangling", params := [("u", .record "User")], retTy := .borrow .string
      , body := .recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string)
      , isCompilerGenerated := false }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadDanglingRet", exports := ["dangling"]
      , adts := [], records := [recInfo], foreigns := [], functions := [badFn], closures := [] }
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty (insertFnDrops prog badFn).body H_out S_out P_out := by
  intro recInfo badFn prog ⟨H_out, S_out, P_out, hHB⟩
  have hBodyEq : (insertFnDrops prog badFn).body =
      .letVal "_ret_0" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_drp_1" .unit (.dropVal (.var "u" (.record "User")) (.record "User"))
          (.atom (.var "_ret_0" (.borrow .string)))) := rfl
  rw [hBodyEq] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨_, _, _, rfl, rfl⟩ | ⟨hB, _, _⟩
        · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | atom hA =>
            exact absurd (hA.1 _ (List.Mem.head _) rfl) (by decide)
        · cases hB

/-- **Falsification Theorem 18 (`REG4-1` direct `_ret_0`):** `HeapBalanced` mathematically REFUTES
    bypassing slot tracking by naming a `.borrow` variable `"_ret_0"` directly, for ANY exit state. -/
theorem heapBalanced_rejects_direct_ret_named_borrow_uaf :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadRetName", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_ret_0" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
          (.cloneVal (.var "_ret_0" (.borrow .string)) .string))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hFS _ _ hR2 =>
      cases hFS with
      | freeShallow hU =>
        rcases hU with ⟨_, _, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
        cases hR2 with
        | cloneVal hW =>
          exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 19 (`REG4-2` compound `letVal` `.borrow` RHS):** `HeapBalanced`
    mathematically REFUTES UAF through a `.borrow` variable bound to a compound `letVal` RHS! -/
theorem heapBalanced_rejects_compound_letVal_borrow_uaf :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCompoundLet", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.letVal "_t" .int (.atom (.intLit 0))
          (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string)))
        (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
          (.cloneVal (.var "p" (.borrow .string)) .string))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | letVal hLit _ _ hInnerP =>
      cases hLit with
      | atom hC =>
        rcases hC with ⟨_, _, rfl⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow, SlotState.empty] at hInnerP
        cases hInnerP
        have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, exitLetSlotState, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets,
                   normalizeProv, List.append_nil, Ty.isBorrow] at hR1
        cases hR1 with
        | letVal hFS _ _ hR2 =>
          cases hFS with
          | freeShallow hU =>
            rcases hU with ⟨_, _, rfl⟩
            simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                       ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
            cases hR2 with
            | cloneVal hW =>
              exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 20 (`REG4-2` compound `caseBool` `.borrow` RHS):** `HeapBalanced`
    mathematically REFUTES UAF through a `.borrow` variable bound to a `caseBool` joining two
    origins (`u.name` vs `v.name`) after freeing `u`! -/
theorem heapBalanced_rejects_compound_caseBool_borrow_uaf :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCompoundCase", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.caseBool (.boolLit true)
          (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
          (.recordProj (.var "v" (.record "User")) "User" 0 (.borrow .string))
          (.borrow .string))
        (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
          (.cloneVal (.var "p" (.borrow .string)) .string))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u", "v"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | caseBool _ _ hT _ hJ1 _ _ _ hNorm hSubT _ _ =>
      cases hT
      have hInP1 : ("u", [FieldStep.record 0], true) ∈
          (if Ty.isBorrow (.borrow .string) then
            normalizeProv (projProv prog ["u", "v"] SlotState.empty (.var "u" (.record "User")) (some "User") (.record 0))
           else carriedBorrowProv prog ["u", "v"] SlotState.empty (.borrow .string) [.var "u" (.record "User")]).origins := by
        simp [projProv, projFieldIsDeclaredBorrow, storedSlotsOf, resolveSlotTargets, normalizeProv, Atom.ty, Ty.unborrow, Ty.isBorrow, prog, recInfo, SlotState.empty]
      rcases hSubT.2 "u" [.record 0] true hInP1 with ⟨cc', hInP', _⟩
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, hNorm, Ty.isBorrow] at hR1
      cases hR1 with
      | letVal hFS _ _ hR2 =>
        cases hFS with
        | freeShallow hU =>
          rcases hU with ⟨_, _, rfl⟩
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | cloneVal hW =>
            have hVal := hW.1 { slotName := "p", rootOwner := "u", path := [.record 0], canConsume := cc', hasUnknown := _ }
              (List.mem_append_left _ (List.mem_map.mpr ⟨("u", [.record 0], cc'), hInP', rfl⟩)) rfl
            simp [slotIsValid] at hVal

/-- **Falsification Theorem 21 (`REG4-2` `H.contains v` borrow alias):** `HeapBalanced`
    mathematically REFUTES aliasing a live owned handle `"u" ∈ H` via `.atom (.var "u" (.borrow _))`
    and cloning `"p"` after `.freeShallow u`! -/
theorem heapBalanced_rejects_atom_owned_handle_borrow_alias_uaf :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadAtomAlias", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string) (.atom (.var "u" (.borrow .string)))
        (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
          (.cloneVal (.var "p" (.borrow .string)) .string))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hA _ _ hR1 =>
    cases hA with
    | atom hC =>
      rcases hC with ⟨_, _, hEq⟩
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEq
      subst hEq
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, atomProv, storedSlotsOf, normalizeProv, Atom.ty, Ty.isBorrow,
                 SlotState.empty] at hR1
      cases hR1 with
      | letVal hFS _ _ hR2 =>
        cases hFS with
        | freeShallow hU =>
          rcases hU with ⟨_, _, rfl⟩
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | cloneVal hW =>
            exact absurd (hW.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 22 (`callClosure` eval-order UAF):** `HeapBalanced` mathematically
    REFUTES calling a borrowed closure slot `"_c"` derived from `"o"` while passing `"o"` by value
    in `args` (which consumes `"o"` before the closure body runs)! -/
theorem heapBalanced_rejects_callClosure_arg_consumes_callee_owner :
    let outerRec : MonoRecord :=
      { monoName := "Outer", baseName := "Outer", fields := [("cb", .fn [.record "Outer"] .int)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCallClo", exports := []
      , adts := [], records := [outerRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_c" (.borrow (.fn [.record "Outer"] .int))
        (.recordProj (.var "o" (.record "Outer")) "Outer" 0 (.borrow (.fn [.record "Outer"] .int)))
        (.callClosure (.var "_c" (.borrow (.fn [.record "Outer"] .int))) [.var "o" (.record "Outer")] .int)
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["o"] SlotState.empty badBody H_out S_out P_out := by
  intro outerRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "o" (.record "Outer")) (some "Outer") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | callClosure hArgs hCal _ =>
      cases hArgs.1 with
      | cons hA0 hNil =>
        cases hNil
        rcases hA0 with ⟨_, _, hMove⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte] at hMove
        rcases hMove with ⟨_, _, rfl⟩
        exact absurd (hCal.1 _ (List.Mem.head _) rfl) (by decide)

/-- **Falsification Theorem 23 (`REG5-1` face 1 — `caseBool` mixing owned proj + caller borrow):**
    `HeapBalanced` mathematically REFUTES dropping `"p"` bound to `caseBool b u.name r` (where `r`
    is a caller-owned borrow param!), for ANY exit state! -/
theorem heapBalanced_rejects_drop_caseBool_mixed_with_caller_borrow :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadMixCaller", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.caseBool (.var "b" .bool)
          (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
          (.atom (.var "r" (.borrow .string)))
          (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "p" (.borrow .string)) .string)
          (.letVal "_fs" .unit (.freeShallow (.var "u" (.record "User")))
            (.atom .unitLit)))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | caseBool _ _ hT hF hJ1 _ _ _ hNorm _ hSubF _ =>
      cases hF with
      | atom hCF =>
        rcases hCF with ⟨_, _, hEqF⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEqF
        subst hEqF
        have hUnkF : (if (Atom.var "r" (.borrow .string)).ty.isBorrow then
            normalizeProv (atomProv prog ["u"] SlotState.empty (.var "r" (.borrow .string)))
            else carriedBorrowProv prog ["u"] SlotState.empty (.borrow .string) [.var "r" (.borrow .string)]).hasUnknown = true := by
          simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go,
                SlotState.empty, normalizeProv]
        have hUnkP' := hSubF.1 hUnkF
        have hS1Sl : _ = [] := hJ1.1
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow] at hR1
        cases hR1 with
        | letVal hD _ _ _ =>
          cases hD with
          | dropVal hCD =>
            rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, hCC, _, _, _, _⟩⟩
            · cases hNB
            · rw [hS1Sl] at hcIn
              simp only [List.append_nil] at hcIn
              rcases List.mem_map.mp hcIn with ⟨⟨o, p, cc⟩, hInN, rfl⟩
              unfold normalizeProv at hInN
              simp only [hUnkP', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hInN
              rcases List.mem_map.mp hInN with ⟨⟨_, _, _⟩, _, hEq⟩
              injection hEq with _ hrest
              injection hrest with _ hccF
              dsimp only at hCC
              rw [← hccF] at hCC; cases hCC

/-- **Falsification Theorem 24 (`REG5-1` face 2 — `caseBool` fabricating phantom origin from `r`/`r`):**
    `HeapBalanced` mathematically REFUTES dropping `"p"` bound to `caseBool b r r` (even with
    another live container `"u" ∈ H` in scope!), for ANY exit state! -/
theorem heapBalanced_rejects_drop_caseBool_phantom_origin :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadPhantomCase", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.caseBool (.var "b" .bool)
          (.atom (.var "r" (.borrow .string)))
          (.atom (.var "r" (.borrow .string)))
          (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "p" (.borrow .string)) .string)
          (.atom .unitLit))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | caseBool _ _ hT hF hJ1 _ _ _ hNorm _ _ hUpper =>
      cases hT with
      | atom hCT =>
        cases hF with
        | atom hCF =>
          rcases hCT with ⟨_, _, hEqT⟩
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEqT
          subst hEqT
          have hS1Sl : _ = [] := hJ1.1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, hNorm, Ty.isBorrow] at hR1
          cases hR1 with
          | letVal hD _ _ _ =>
            cases hD with
            | dropVal hCD =>
              rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, _, _, _, _, _⟩⟩
              · cases hNB
              · rw [hS1Sl] at hcIn
                simp only [List.append_nil] at hcIn
                rcases List.mem_map.mp hcIn with ⟨⟨o, p, cc⟩, hInP', rfl⟩
                rcases hUpper o p cc hInP' with ⟨c1, h1⟩ | ⟨c2, h2⟩
                · simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop,
                        tyNeedsDrop.go, SlotState.empty, normalizeProv] at h1
                · simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop,
                        tyNeedsDrop.go, SlotState.empty, normalizeProv] at h2

/-- **Falsification Theorem 25 (`REG5-1` `caseInt` analog):** `HeapBalanced` mathematically
    REFUTES fabricating a phantom origin in `caseInt tag [] r` and dropping `"p"`, for ANY exit state! -/
theorem heapBalanced_rejects_drop_caseInt_phantom_origin :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadPhantomInt", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.caseInt (.var "k" .int) [] (.atom (.var "r" (.borrow .string))) (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "p" (.borrow .string)) .string)
          (.atom .unitLit))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | caseInt brInfos _ _ hLen _ _ hDef hJD _ hUpper _ _ hNorm =>
      cases brInfos with
      | cons _ _ => cases hLen
      | nil =>
      cases hDef with
      | atom hCD0 =>
        rcases hCD0 with ⟨_, _, hEqD⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEqD
        subst hEqD
        have hS1Sl : _ = [] := hJD.1
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, hNorm, Ty.isBorrow] at hR1
        cases hR1 with
        | letVal hD _ _ _ =>
          cases hD with
          | dropVal hCD =>
            rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, _, _, _, _, _⟩⟩
            · cases hNB
            · rw [hS1Sl] at hcIn
              simp only [List.append_nil] at hcIn
              rcases List.mem_map.mp hcIn with ⟨⟨o, p, cc⟩, hInP', rfl⟩
              rcases hUpper o p cc hInP' with ⟨_, hInNil, _, _⟩ | ⟨c2, h2⟩
              · cases hInNil
              · simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop,
                      tyNeedsDrop.go, SlotState.empty, normalizeProv] at h2

/-- **Falsification Theorem 26 (`REG5-2` unbound `H.contains` `callClosure` callee):**
    `HeapBalanced` mathematically REFUTES calling an unbound type-punned borrow callee
    `.var "o" (.borrow (.fn ...))` while `"o"` is moved in `args`, for ANY exit state! -/
theorem heapBalanced_rejects_callClosure_unbound_owned_callee_moved_in_arg :
    let outerRec : MonoRecord :=
      { monoName := "Outer", baseName := "Outer", fields := [("x", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadUnboundClo", exports := []
      , adts := [], records := [outerRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .callClosure (.var "o" (.borrow (.fn [.record "Outer"] .int)))
                   [.var "o" (.record "Outer")] .int
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["o"] SlotState.empty badBody H_out S_out P_out := by
  intro outerRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | callClosure hArgs _ hPV =>
    cases hArgs.1 with
    | cons hA0 hNil =>
      cases hNil
      rcases hA0 with ⟨_, _, hMove⟩
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte] at hMove
      rcases hMove with ⟨_, _, rfl⟩
      have hInBP : ("o", [], false) ∈
          (borrowProv ["o"] SlotState.empty (.var "o" (.borrow (.fn [.record "Outer"] .int)))).origins := by
        simp [borrowProv, resolveSlotTargets]
      have hVal := hPV "o" [] false hInBP
      simp [slotIsValid] at hVal

/-- **Falsification Theorem 27 (`REG5-2` `HeapReadWholeAtom` blast radius):**
    `HeapBalanced` mathematically REFUTES `cloneVal (.var "u" (.borrow (.record "User")))` on an
    owned container `"u" ∈ H` that already has a consumed child field `("u", [.record 0])`! -/
theorem heapBalanced_rejects_cloneVal_punned_borrow_on_partial_owner :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadPunnedClone", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.cloneVal (.var "u" (.borrow (.record "User"))) (.record "User")))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | cloneVal hW =>
            have hInBP : ("u", [], false) ∈
                (borrowProv ["u"] { slots := [{ slotName := "_om_1", rootOwner := "u", path := [.record 0], canConsume := true, hasUnknown := false }]
                                  , consumed := [("u", [.record 0])] }
                  (.var "u" (.borrow (.record "User")))).origins := by
              simp [borrowProv, resolveSlotTargets]
            have hVal := hW.2.1 "u" [] false hInBP
            exact absurd hVal (by decide)

/-- **Falsification Theorem 28 (`REG5-1` statement-level `hUpper` isolation for `caseBool`):**
    Proves directly that ANY `HeapBalanced` derivation of `caseBool b r r` (even with `"u" ∈ H` in
    scope!) MUST satisfy `P_out.origins = []` — strictly fails if `hUpper` is removed even when
    `hasUnknown = true`! -/
theorem heapBalanced_caseBool_caller_borrow_origins_nil :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "UpperCaseBool", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let expr : CoreExpr :=
      .caseBool (.var "b" .bool)
        (.atom (.var "r" (.borrow .string)))
        (.atom (.var "r" (.borrow .string)))
        (.borrow .string)
    ∀ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty expr H_out S_out P_out -> P_out.origins = [] := by
  intro recInfo prog expr H_out S_out P_out hHB
  dsimp only [expr] at hHB
  cases hHB with
  | caseBool _ _ hT hF _ _ _ _ _ _ _ hUpper =>
    cases hT; cases hF
    cases hOs : P_out.origins with
    | nil => rfl
    | cons x _ =>
      rcases x with ⟨o, p, cc⟩
      rcases hUpper o p cc (hOs ▸ List.Mem.head _) with ⟨c1, h1⟩ | ⟨c2, h2⟩
      · simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop,
              tyNeedsDrop.go, SlotState.empty, normalizeProv] at h1
      · simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop,
              tyNeedsDrop.go, SlotState.empty, normalizeProv] at h2

/-- **Falsification Theorem 29 (`REG5-1` statement-level `hUpper` isolation for `caseInt`):**
    Proves directly that ANY `HeapBalanced` derivation of `caseInt k [] r` MUST satisfy
    `P_out.origins = []` — strictly fails if `hUpper` is removed even when `hasUnknown = true`! -/
theorem heapBalanced_caseInt_caller_borrow_origins_nil :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "UpperCaseInt", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let expr : CoreExpr :=
      .caseInt (.var "k" .int) [] (.atom (.var "r" (.borrow .string))) (.borrow .string)
    ∀ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty expr H_out S_out P_out -> P_out.origins = [] := by
  intro recInfo prog expr H_out S_out P_out hHB
  dsimp only [expr] at hHB
  cases hHB with
  | caseInt brInfos _ _ hLen _ _ hDef _ _ hUpper _ _ =>
    cases brInfos with
    | cons _ _ => cases hLen
    | nil =>
      cases hDef
      cases hOs : P_out.origins with
      | nil => rfl
      | cons x _ =>
        rcases x with ⟨o, p, cc⟩
        rcases hUpper o p cc (hOs ▸ List.Mem.head _) with ⟨_, hInNil, _, _⟩ | ⟨c2, h2⟩
        · cases hInNil
        · simp [Atom.ty, Ty.isBorrow, atomProv, SlotProv.opaque, CoreProgram.needsDrop, tyNeedsDrop,
                tyNeedsDrop.go, SlotState.empty, normalizeProv] at h2

/-- **Falsification Theorem 30 (`REG6-1` untyped non-borrow branch `.stringLit` in `.borrow` `caseBool`):**
    `HeapBalanced` mathematically REFUTES merging `u.name` with `.stringLit "hello"` inside a
    `.borrow`-typed `caseBool` and dropping `"p"`, because `.stringLit` carries `SlotProv.opaque`
    (`hasUnknown = true`) rather than `SlotProv.bottom`! -/
theorem heapBalanced_rejects_drop_caseBool_mixed_with_nonborrow_stringLit :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadMixStrLit", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.caseBool (.var "b" .bool)
          (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
          (.stringLit "hello")
          (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "p" (.borrow .string)) .string)
          (.atom .unitLit))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | caseBool _ _ _ hF hJ1 _ _ _ _ _ hSubF _ =>
      cases hF
      have hUnkP' : _ = true := hSubF.1 rfl
      have hS1Sl : _ = [] := hJ1.1
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, Ty.isBorrow] at hR1
      cases hR1 with
      | letVal hD _ _ _ =>
        cases hD with
        | dropVal hCD =>
          rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, hCC, _, _, _, _⟩⟩
          · cases hNB
          · rw [hS1Sl] at hcIn
            simp only [List.append_nil] at hcIn
            rcases List.mem_map.mp hcIn with ⟨⟨o, p, cc⟩, hInN, rfl⟩
            unfold normalizeProv at hInN
            simp only [hUnkP', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hInN
            rcases List.mem_map.mp hInN with ⟨⟨_, _, _⟩, _, hEq⟩
            injection hEq with _ hrest
            injection hrest with _ hccF
            dsimp only at hCC
            rw [← hccF] at hCC; cases hCC

/-- **Falsification Theorem 31 (`REG6-1` `caseInt` untyped non-borrow `.stringLit` branch):**
    `HeapBalanced` mathematically REFUTES merging `(0, .stringLit "hello")` with `u.name` in a
    `.borrow`-typed `caseInt` and dropping `"p"`, for ANY exit state! -/
theorem heapBalanced_rejects_drop_caseInt_mixed_with_nonborrow_stringLit :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadMixStrLitInt", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "p" (.borrow .string)
        (.caseInt (.var "k" .int)
          [(0, .stringLit "hello")]
          (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
          (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "p" (.borrow .string)) .string)
          (.atom .unitLit))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hRhs _ _ hR1 =>
    cases hRhs with
    | caseInt brInfos _ _ hLen hBrsHB hBrsMeta _ hJD _ _ _ _ _ =>
      cases brInfos with
      | nil => cases hLen
      | cons sp0 rest =>
        rcases sp0 with ⟨S0, P0⟩
        have hHB0 := hBrsHB 0 (by simp) (by simp)
        have hSub0 := (hBrsMeta 0 (by simp) (by simp)).2
        simp only [List.getElem_cons_zero] at hHB0 hSub0
        cases hHB0
        have hUnkP' : _ = true := hSub0.1 rfl
        have hS1Sl : _ = [] := hJD.1
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                   ↓reduceIte, bindSlotProv, Ty.isBorrow] at hR1
        cases hR1 with
        | letVal hD _ _ _ =>
          cases hD with
          | dropVal hCD =>
            rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, hCC, _, _, _, _⟩⟩
            · cases hNB
            · rw [hS1Sl] at hcIn
              simp only [List.append_nil] at hcIn
              rcases List.mem_map.mp hcIn with ⟨⟨o, p, cc⟩, hInN, rfl⟩
              unfold normalizeProv at hInN
              simp only [hUnkP', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hInN
              rcases List.mem_map.mp hInN with ⟨⟨_, _, _⟩, _, hEq⟩
              injection hEq with _ hrest
              injection hrest with _ hccF
              dsimp only at hCC
              rw [← hccF] at hCC; cases hCC

/-- **Falsification Theorem 32 (`REG6-2` face 1 — partially-consumed owner in `recordSetInPlace`):**
    `HeapBalanced` mathematically REFUTES passing type-punned `.var "u" (.borrow (.record "User"))`
    to `recordSetInPlace` after dropping `u.name`! -/
theorem heapBalanced_rejects_recordSetInPlace_punned_borrow_on_partial_owner :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadPunnedSet", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_om_1" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_d1" .unit (.dropVal (.var "_om_1" (.borrow .string)) .string)
          (.recordSetInPlace (.var "u" (.borrow (.record "User"))) "User" 0 .unitLit .unit))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets, normalizeProv, List.append_nil,
               Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ _ hR2 =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, _, _, _, _, rfl, rfl⟩⟩
        · cases hNB
        · simp at hIn1; subst hIn1
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                     ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go] at hR2
          cases hR2 with
          | recordSetInPlace hSet =>
            rcases hSet with ⟨_, hTyEq, _, _, _, _, _⟩
            cases hTyEq

/-- **Falsification Theorem 33 (`REG6-2` face 2 — move-then-borrow aliasing in `recordSetInPlace`):**
    `HeapBalanced` mathematically REFUTES moving `"u"` as `target` while passing type-punned
    `.var "u" (.borrow _)` as `val` in `recordSetInPlace`! -/
theorem heapBalanced_rejects_recordSetInPlace_move_then_borrow_alias :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadSetAlias", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .recordSetInPlace (.var "u" (.record "User")) "User" 0 (.var "u" (.borrow (.record "User"))) .unit
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | recordSetInPlace hSet =>
    rcases hSet with ⟨_, _, _, _, _, hV, hPV⟩
    rcases hV with ⟨_, _, hKeep⟩
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hKeep
    subst hKeep
    have hInBP : ("u", [], false) ∈
        (borrowProv ["u"] SlotState.empty (.var "u" (.borrow (.record "User")))).origins := by
      simp [borrowProv, resolveSlotTargets, storedSlotsOf, SlotState.empty]
    have hVal := hPV rfl "u" [] false hInBP
    simp [slotIsValid] at hVal

/-- **Falsification Theorem 34 (`REG6-2` symmetric borrow-then-move aliasing in `callDirect`):**
    `HeapBalanced` mathematically REFUTES passing `[.var "u" (.borrow _), .var "u" (.record "User")]`
    to `callDirect` (borrowing `"u"` in arg 1 while moving `"u"` in arg 2)! -/
theorem heapBalanced_rejects_callDirect_borrow_then_move_alias :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCallAlias", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .callDirect "f" [.var "u" (.borrow (.record "User")), .var "u" (.record "User")] .int
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | callDirect hArgs =>
    cases hArgs.1 with
    | cons hA0 hRest =>
      cases hRest with
      | cons hA1 hNil =>
        cases hNil
        rcases hA0 with ⟨_, _, hKeep⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hKeep
        subst hKeep
        rcases hA1 with ⟨_, _, hMove⟩
        simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte] at hMove
        rcases hMove with ⟨_, _, rfl⟩
        have hPV := hArgs.2 (.var "u" (.borrow (.record "User"))) (List.Mem.head _) rfl
        have hInBP : ("u", [], false) ∈
            (borrowProv ["u"] SlotState.empty (.var "u" (.borrow (.record "User")))).origins := by
          simp [borrowProv, resolveSlotTargets]
        have hVal := hPV "u" [] false hInBP
        simp [slotIsValid] at hVal

/-- **Falsification Theorem 35 (`freeShallow` type-punned `.borrow` rejection):**
    `HeapBalanced` mathematically REFUTES `freeShallow (.var "u" (.borrow (.record "User")))`! -/
theorem heapBalanced_rejects_freeShallow_punned_borrow :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadFreeBorrow", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    ¬ ∃ H_out S_out P_out,
      HeapBalanced prog ["u"] SlotState.empty (.freeShallow (.var "u" (.borrow (.record "User")))) H_out S_out P_out := by
  intro recInfo prog ⟨H_out, S_out, P_out, hHB⟩
  cases hHB with
  | freeShallow hU =>
    rcases hU with ⟨hNB, _, _⟩
    cases hNB

/-- **Discriminating Theorem (`C2-S1-5`):** For a multi-parameter function `fn(a : String, b : String) = 0`,
    `insertFnDrops` drops `"b"` FIRST and `"a"` SECOND (true reverse lexical order!). -/
theorem insertFnDrops_multi_param_reverse_lexical_order :
    let fn : CoreFn :=
      { name := "twoParams", params := [("a", .string), ("b", .string)], retTy := .int
      , body := .atom (.intLit 0), isCompilerGenerated := false }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "RevOrder", exports := ["twoParams"]
      , adts := [], records := [], foreigns := [], functions := [fn], closures := [] }
    (insertFnDrops prog fn).body =
      .letVal "_drp_1" .unit (.dropVal (.var "b" .string) .string)
        (.letVal "_drp_0" .unit (.dropVal (.var "a" .string) .string)
          (.atom (.intLit 0))) := rfl

/-- **Falsification Theorem 36 (`C2-S1-1` model gap — declared `.borrow` field projection):**
    `HeapBalanced` mathematically REFUTES projecting a declared `.borrow .string` field out of
    owned `View = { text : &String }` and `.dropVal`'ing it! -/
theorem heapBalanced_rejects_dropVal_declared_borrow_field :
    let viewRec : MonoRecord :=
      { monoName := "View", baseName := "View", fields := [("text", .borrow .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadDropBorrowField", exports := []
      , adts := [], records := [viewRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_rf_0" (.borrow .string) (.recordProj (.var "v" (.record "View")) "View" 0 (.borrow .string))
        (.letVal "_dp_1" .unit (.dropVal (.var "_rf_0" (.borrow .string)) .string)
          (.freeShallow (.var "v" (.record "View"))))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["v"] SlotState.empty badBody H_out S_out P_out := by
  intro viewRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP _ _ hR1 =>
    cases hP
    have hF : projFieldIsDeclaredBorrow prog (.var "v" (.record "View")) (some "View") (.record 0) = true := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf,
               resolveSlotTargets, normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hD _ _ _ =>
      cases hD with
      | dropVal hC =>
        rcases hC with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, hCC, _, _, _, _⟩⟩
        · cases hNB
        · simp at hcIn; subst hcIn; cases hCC

/-- **Falsification Theorem 37 (`C2-S1-4` — cross-tag `.ctorProj` aliasing on untyped Core IR):**
    `HeapBalanced` mathematically REFUTES projecting field index `0` under tag `0` and tag `1`
    and dropping both (`pathsOverlap` compares field indices regardless of tag)! -/
theorem heapBalanced_rejects_ctorProj_different_tag_same_idx_double_drop :
    let adtInfo : MonoAdt :=
      { monoName := "Either", baseName := "Either", repr := .unboxedTagged
      , ctors := [{ name := "L", tag := 0, fields := [.string] }, { name := "R", tag := 1, fields := [.string] }] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCrossTag", exports := []
      , adts := [adtInfo], records := [], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "_p0" (.borrow .string) (.ctorProj (.var "x" (.adt "Either")) "Either" 0 0 (.borrow .string))
        (.letVal "_p1" (.borrow .string) (.ctorProj (.var "x" (.adt "Either")) "Either" 1 0 (.borrow .string))
          (.letVal "_d0" .unit (.dropVal (.var "_p0" (.borrow .string)) .string)
            (.letVal "_d1" .unit (.dropVal (.var "_p1" (.borrow .string)) .string)
              (.freeShallow (.var "x" (.adt "Either"))))))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["x"] SlotState.empty badBody H_out S_out P_out := by
  intro adtInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hP0 _ _ hR1 =>
    cases hP0
    have hF0 : projFieldIsDeclaredBorrow prog (.var "x" (.adt "Either")) (some "Either") (.ctor 0 0) = false := rfl
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, projProv, hF0, storedSlotsOf, resolveSlotTargets,
               normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hP1 _ _ hR2 =>
      cases hP1
      have hF1 : projFieldIsDeclaredBorrow prog (.var "x" (.adt "Either")) (some "Either") (.ctor 1 0) = false := rfl
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF1, storedSlotsOf, resolveSlotTargets,
                 normalizeProv, Ty.isBorrow] at hR2
      cases hR2 with
      | letVal hD0 _ _ hR3 =>
        cases hD0 with
        | dropVal hC0 =>
          rcases hC0 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c0, hIn0, hNm0, _, _, _, rfl, rfl⟩⟩
          · cases hNB
          · simp at hIn0
            rcases hIn0 with rfl | rfl
            · simp at hNm0
            · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore,
                         tyCanCarryBorrowCore.go] at hR3
              cases hR3 with
              | letVal hD1 _ _ _ =>
                cases hD1 with
                | dropVal hC1 =>
                  rcases hC1 with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c1, hIn1, hNm1, _, hVal1, _, _, _⟩⟩
                  · cases hNB
                  · simp at hIn1
                    rcases hIn1 with rfl | rfl
                    · exact absurd hVal1 (by decide)
                    · simp at hNm1

/-- **Falsification Theorem 38 (`C2-S1-3` — closure capturing local borrow used after owner drop):**
    `HeapBalanced` mathematically REFUTES `r = borrowVal s; f = makeClosure clo [r]; dropVal s; callClosure f []`! -/
theorem heapBalanced_rejects_closure_capture_borrow_uaf :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadCloBorrow", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
        (.letVal "f" (.fn [] .int) (.makeClosure "clo_0" [.var "r" (.borrow .string)] (.fn [] .int))
          (.letVal "_d" .unit (.dropVal (.var "s" .string) .string)
            (.callClosure (.var "f" (.fn [] .int)) [] .int)))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["s"] SlotState.empty badBody H_out S_out P_out := by
  intro prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hB _ _ hR1 =>
    cases hB
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, borrowProv, resolveSlotTargets, storedSlotsOf,
               normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hMk _ _ hR2 =>
      cases hMk with
      | makeClosure hCaps =>
        cases hCaps.1 with
        | cons hCap0 hNil =>
          cases hNil
          rcases hCap0 with ⟨_, _, hEq⟩
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEq
          subst hEq
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte,
                     bindSlotProv, carriedBorrowProv, atomCarriedOrigins, borrowProv,
                     resolveSlotTargets, storedSlotsOf, normalizeProv, Ty.isBorrow,
                     Atom.ty, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go,
                     List.flatMap_cons, List.flatMap_nil, List.append_nil] at hR2
          cases hR2 with
          | letVal hD _ _ hR3 =>
            cases hD with
            | dropVal hCD =>
              rcases hCD with ⟨_, _, _, rfl, rfl⟩ | ⟨hB', _, _⟩
              · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                           ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore,
                           tyCanCarryBorrowCore.go] at hR3
                cases hR3 with
                | callClosure hArgs hCal _ =>
                  cases hArgs.1
                  exact absurd (hCal.1 _ (List.Mem.head _) rfl) (by decide)
              · cases hB'

/-- **Falsification Theorem 39 (`C2-S1-3` — record storing local borrow used after owner drop):**
    `HeapBalanced` mathematically REFUTES `r = borrowVal s; v = makeRecord "View" [r]; dropVal s; atom v`! -/
theorem heapBalanced_rejects_record_stored_borrow_uaf :
    let viewRec : MonoRecord :=
      { monoName := "View", baseName := "View", fields := [("text", .borrow .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadRecBorrow", exports := []
      , adts := [], records := [viewRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
        (.letVal "v" (.record "View") (.makeRecord "View" [.var "r" (.borrow .string)] (.record "View"))
          (.letVal "_d" .unit (.dropVal (.var "s" .string) .string)
            (.atom (.var "v" (.record "View")))))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["s"] SlotState.empty badBody H_out S_out P_out := by
  intro viewRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hB _ _ hR1 =>
    cases hB
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, borrowProv, resolveSlotTargets, storedSlotsOf,
               normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hMk _ _ hR2 =>
      cases hMk with
      | makeRecord hFs =>
        cases hFs.1 with
        | cons hF0 hNil =>
          cases hNil
          rcases hF0 with ⟨_, _, hEq⟩
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEq
          subst hEq
          have hCarryView : tyCanCarryBorrowCore prog (.record "View") = true := rfl
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte,
                     bindSlotProv, carriedBorrowProv, hCarryView, atomCarriedOrigins, borrowProv,
                     resolveSlotTargets, storedSlotsOf, normalizeProv, Ty.isBorrow,
                     Atom.ty, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hR2
          cases hR2 with
          | letVal hD _ _ hR3 =>
            cases hD with
            | dropVal hCD =>
              rcases hCD with ⟨_, _, _, rfl, rfl⟩ | ⟨hB', _, _⟩
              · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                           ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore,
                           tyCanCarryBorrowCore.go] at hR3
                cases hR3 with
                | atom hA =>
                  exact absurd (hA.1 _ (List.Mem.head _) rfl) (by decide)
              · cases hB'

/-- **Falsification Theorem 40 (`C2-S1-6` — `recordSetInPlace` overwriting heap field without drop):**
    `HeapBalanced` mathematically REFUTES overwriting a `String` field in `User` via
    `recordSetInPlace` without first consuming/dropping the old `String` field (catches leak)! -/
theorem heapBalanced_rejects_recordSetInPlace_overwrite_without_drop :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadOverwriteLeak", exports := []
      , adts := [], records := [recInfo], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .recordSetInPlace (.var "u" (.record "User")) "User" 0 (.var "s" .string) (.record "User")
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u", "s"] SlotState.empty badBody H_out S_out P_out := by
  intro recInfo prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | recordSetInPlace hSet =>
    rcases hSet with ⟨_, _, _, _, hField, _, _⟩
    have hNeeds : recordFieldNeedsDrop prog "User" 0 = true := rfl
    rw [hNeeds] at hField
    simp only [↓reduceIte, SlotState.empty] at hField
    cases hField.1

/-- **Non-Vacuity Witness 3 (`C2-S1-6`):** Proves that `Lower.lean`'s exact `lowerSingleRecordUpdate`
    emission (`_oldf = recordProj u "User" 0; dropVal _oldf; recordSetInPlace u "User" 0 newStr`)
    satisfies `AffineValid` AND `insertFnDrops_zero_leak_zero_double_free`! -/
theorem affineValid_lowered_recordUpdate_non_vacuity_witness :
    let recInfo : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string), ("age", .int)] }
    let body : CoreExpr :=
      .letVal "_oldf_0" (.borrow .string) (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string))
        (.letVal "_drpf_1" .unit (.dropVal (.var "_oldf_0" (.borrow .string)) .string)
          (.recordSetInPlace (.var "u" (.record "User")) "User" 0 (.var "s" .string) (.record "User")))
    let fn : CoreFn :=
      { name := "setName", params := [("u", .record "User"), ("s", .string)], retTy := .record "User"
      , body := body, isCompilerGenerated := false }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "WitnessRecUpd", exports := ["setName"]
      , adts := [], records := [recInfo], foreigns := [], functions := [fn], closures := [] }
    let sEnd : SlotState := { slots := [], consumed := [("u", [.record 0])] }
    AffineValid prog [("s", .string), ("u", .record "User")] SlotState.empty body sEnd SlotProv.opaque ∧
    HeapBalanced prog ["s", "u"] SlotState.empty (insertFnDrops prog fn).body [] sEnd SlotProv.opaque := by
  intro recInfo body fn prog sEnd
  let sMid : SlotState :=
    { slots := [{ slotName := "_oldf_0", rootOwner := "u", path := [.record 0], canConsume := true }]
    , consumed := [("u", [.record 0])] }
  have hF0Proj : projFieldIsDeclaredBorrow prog (.var "u" (.record "User")) (some "User") (.record 0) = false := rfl
  have hNeedRec0 : recordFieldNeedsDrop prog "User" 0 = true := rfl
  have hCarryUser : tyCanCarryBorrowCore prog (.record "User") = false := rfl
  have hUserND : prog.needsDrop (.record "User") = true := rfl
  have hStrND : prog.needsDrop .string = true := rfl
  have hAff : AffineValid prog [("s", .string), ("u", .record "User")] SlotState.empty body sEnd SlotProv.opaque := by
    refine ⟨SlotState.empty, { origins := [("u", [.record 0], true)], hasUnknown := false }, sMid,
      ⟨⟨⟨(fun _ h => by cases h), fun _ => by simp⟩,
        by simp [resolveSlotTargets, SlotState.empty]⟩,
       rfl, by simp [projProv, hF0Proj, storedSlotsOf, resolveSlotTargets, normalizeProv, Ty.isBorrow, SlotState.empty]⟩,
      rfl, (fun _ => rfl), ?_⟩
    intro f0 u0 hD0; dsimp only; intro _
    have hF0 : ∃ f0', f0 = f0' + 1 := by
      cases f0 with | zero => simp [exprDepth] at hD0 | succ k => exact ⟨k, rfl⟩
    rcases hF0 with ⟨f0', rfl⟩
    have hR0 : insertDropsExpr (f0' + 1) prog [("s", .string), ("u", .record "User")] u0
        (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string)) =
        (.recordProj (.var "u" (.record "User")) "User" 0 (.borrow .string),
         [("s", .string), ("u", .record "User")], false, u0) := rfl
    simp only [hR0, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, normalizeProv, Ty.isBorrow, SlotState.empty]
    refine ⟨(fun _ => ⟨by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩),
            notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
    · refine ⟨sMid, SlotProv.opaque, sMid,
        ⟨Or.inr ⟨rfl, by simp,
          ⟨{ slotName := "_oldf_0", rootOwner := "u", path := [.record 0], canConsume := true },
           List.Mem.head _, rfl, rfl, by decide,
           (fun c' hc' _ => by simp at hc'; exact hc'),
           by simp [consumeAtomUncond, removeLive], rfl⟩⟩, rfl⟩,
        rfl, (fun h => by cases h), ?_⟩
      intro f1 u1 hD1; dsimp only; intro _
      have hF1 : ∃ f1', f1 = f1' + 1 := by
        cases f1 with | zero => simp [exprDepth] at hD1 | succ k => exact ⟨k, rfl⟩
      rcases hF1 with ⟨f1', rfl⟩
      have hR1 : insertDropsExpr (f1' + 1) prog [("s", .string), ("u", .record "User")] u1
          (.dropVal (.var "_oldf_0" (.borrow .string)) .string) =
          (.dropVal (.var "_oldf_0" (.borrow .string)) .string,
           [("s", .string), ("u", .record "User")], false, u1) := rfl
      simp only [hR1, CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore, tyCanCarryBorrowCore.go]
      refine ⟨(fun h => by rcases h with h | h <;> cases h),
              notRetName_of_ne_ret_prefix (by decide), ?_, ?_⟩
      · refine ⟨⟨by intro c hc hNm; simp [sMid] at hc; subst hc; simp at hNm,
                 rfl, rfl, by simp,
                 by simp [hNeedRec0, sMid],
                 ⟨by intro c hc hNm; simp [sMid] at hc; subst hc; simp at hNm,
                  by intro o p cc hm
                     simp [borrowProv, resolveSlotTargets, storedSlotsOf, sMid] at hm
                     rcases hm with ⟨rfl, rfl, rfl⟩; decide,
                  by simp [consumeAtoms, consumeAtom, removeLive, hStrND, hUserND, noConsumedFields, sMid]⟩,
                 fun h => by rw [Atom.ty, hStrND] at h; cases h⟩,
                rfl,
                by simp [carriedBorrowProv, hCarryUser]⟩
      · intro _ _ hAny
        rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
        have hpIn := insertDropsExpr_liveOut_mem (f1' + 1) prog [("s", .string), ("u", .record "User")] u1 _ p hp
        simp at hpIn; rcases hpIn with rfl | rfl <;> simp at hpEq
    · intro _ _ hAny
      rcases List.any_eq_true.mp hAny with ⟨p, hp, hpEq⟩
      have hpIn := insertDropsExpr_liveOut_mem (f0' + 1) prog [("s", .string), ("u", .record "User")] u0 _ p hp
      simp at hpIn; rcases hpIn with rfl | rfl <;> simp at hpEq
  have hMain := insertFnDrops_zero_leak_zero_double_free prog fn sEnd SlotProv.opaque rfl (by decide) (by decide)
    (by
      intro n hn
      have hFilt : (fn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst = ["u", "s"] := rfl
      rw [hFilt] at hn
      simp at hn
      rcases hn with rfl | rfl <;> exact notRetName_of_ne_ret_prefix (by decide))
    (by
      have hRemNil : (insertDropsExpr 8192 prog
          (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.1 = [] := rfl
      intro n hn; rw [hRemNil] at hn; cases hn)
    rfl
    hAff
  have hDivFalse : (insertDropsExpr 8192 prog
      (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse 0 fn.body).2.2.1 = false := rfl
  rw [hDivFalse] at hMain
  exact ⟨hAff, hMain⟩

/-- **Falsification Theorem 41 (`REG-S1B-1` — `.binary .arrayPush` storing local borrow UAF):**
    `HeapBalanced` mathematically REFUTES pushing local borrow `r = borrowVal s` into an array
    via `.binary .arrayPush`, dropping `s`, and then returning/using `a1`! -/
theorem heapBalanced_rejects_binary_arrayPush_borrow_uaf :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadPushBorrow", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let arrTy : Ty := .array (.borrow .string)
    let badBody : CoreExpr :=
      .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
        (.letVal "a0" arrTy (.makeArray [] (.borrow .string))
          (.letVal "a1" arrTy (.binary .arrayPush (.var "a0" arrTy) (.var "r" (.borrow .string)) arrTy)
            (.letVal "_d" .unit (.dropVal (.var "s" .string) .string)
              (.atom (.var "a1" arrTy)))))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["s"] SlotState.empty badBody H_out S_out P_out := by
  intro prog arrTy badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hB _ _ hR1 =>
    cases hB
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, borrowProv, resolveSlotTargets, storedSlotsOf,
               normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hMk _ _ hR2 =>
      cases hMk with
      | makeArray hAs =>
        cases hAs.1
        have hArrND : prog.needsDrop arrTy = true := rfl
        have hArrCarry : tyCanCarryBorrowCore prog arrTy = true := rfl
        simp only [hArrND, ↓reduceIte, bindSlotProv, carriedBorrowProv, hArrCarry,
                   Ty.isBorrow, List.flatMap_nil] at hR2
        cases hR2 with
        | letVal hBin _ _ hR3 =>
          cases hBin with
          | binary hBAs =>
            cases hBAs.1 with
            | cons hA0 hRest =>
              cases hRest with
              | cons hA1 hNil =>
                cases hNil
                rcases hA0 with ⟨_, _, hM0⟩
                simp only [hArrND, ↓reduceIte] at hM0
                rcases hM0 with ⟨_, _, rfl⟩
                rcases hA1 with ⟨_, _, hM1⟩
                simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hM1
                subst hM1
                simp only [hArrND, ↓reduceIte, bindSlotProv, carriedBorrowProv, hArrCarry,
                           atomCarriedOrigins, borrowProv, resolveSlotTargets, storedSlotsOf,
                           normalizeProv, Ty.isBorrow, Atom.ty, List.flatMap_cons, List.flatMap_nil,
                           List.append_nil, List.filter_cons, bne_self_eq_false, Bool.false_eq_true] at hR3
                cases hR3 with
                | letVal hD _ _ hR4 =>
                  cases hD with
                  | dropVal hCD =>
                    rcases hCD with ⟨_, _, _, rfl, rfl⟩ | ⟨hB', _, _⟩
                    · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                                 ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore,
                                 tyCanCarryBorrowCore.go] at hR4
                      cases hR4 with
                      | atom hAt =>
                        exact absurd (hAt.1 _ (List.Mem.head _) rfl) (by decide)
                    · cases hB'

/-- **Falsification Theorem 42 (`REG-S1B-2` — `atomProv` borrow-alias of live borrow-carrying record UAF):**
    `HeapBalanced` mathematically REFUTES aliasing a live `View = { text : &String }` via
    `rv = atom (.var "v" (&View))`, projecting `x = recordProj rv "View" 0`, dropping `s`, and
    cloning `x`! -/
theorem heapBalanced_rejects_atom_borrow_alias_of_stored_borrow_record_uaf :
    let viewRec : MonoRecord :=
      { monoName := "View", baseName := "View", fields := [("text", .borrow .string)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadAtomStoredBorrow", exports := []
      , adts := [], records := [viewRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
        (.letVal "v" (.record "View") (.makeRecord "View" [.var "r" (.borrow .string)] (.record "View"))
          (.letVal "rv" (.borrow (.record "View")) (.atom (.var "v" (.borrow (.record "View"))))
            (.letVal "x" (.borrow .string) (.recordProj (.var "rv" (.borrow (.record "View"))) "View" 0 (.borrow .string))
              (.letVal "_d" .unit (.dropVal (.var "s" .string) .string)
                (.cloneVal (.var "x" (.borrow .string)) .string)))))
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["s"] SlotState.empty badBody H_out S_out P_out := by
  intro viewRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | letVal hB _ _ hR1 =>
    cases hB
    simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
               ↓reduceIte, bindSlotProv, borrowProv, resolveSlotTargets, storedSlotsOf,
               normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
    cases hR1 with
    | letVal hMk _ _ hR2 =>
      cases hMk with
      | makeRecord hFs =>
        cases hFs.1 with
        | cons hF0 hNil =>
          cases hNil
          rcases hF0 with ⟨_, _, hEq⟩
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEq
          subst hEq
          have hCarryView : tyCanCarryBorrowCore prog (.record "View") = true := rfl
          simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, ↓reduceIte,
                     bindSlotProv, carriedBorrowProv, hCarryView, atomCarriedOrigins, borrowProv,
                     resolveSlotTargets, storedSlotsOf, normalizeProv, Ty.isBorrow,
                     Atom.ty, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hR2
          cases hR2 with
          | letVal hAt _ _ hR3 =>
            cases hAt with
            | atom hAC =>
              rcases hAC with ⟨_, _, hEqA⟩
              simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true, ↓reduceIte] at hEqA
              subst hEqA
              simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                         ↓reduceIte, bindSlotProv, atomProv, storedSlotsOf, normalizeProv,
                         Atom.ty, Ty.isBorrow] at hR3
              cases hR3 with
              | letVal hP _ _ hR4 =>
                cases hP
                have hF : projFieldIsDeclaredBorrow prog (.var "rv" (.borrow (.record "View"))) (some "View") (.record 0) = true := rfl
                simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                           ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets,
                           normalizeProv, Ty.isBorrow] at hR4
                cases hR4 with
                | letVal hD _ _ hR5 =>
                  cases hD with
                  | dropVal hCD =>
                    rcases hCD with ⟨_, _, _, rfl, rfl⟩ | ⟨hB', _, _⟩
                    · simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                                 ↓reduceIte, bindSlotProv, Ty.isBorrow, tyCanCarryBorrowCore,
                                 tyCanCarryBorrowCore.go] at hR5
                      cases hR5 with
                      | cloneVal hCl =>
                        exact absurd (hCl.1 _ (List.Mem.tail _ (List.Mem.head _)) rfl) (by decide)
                    · cases hB'

/-- **Falsification Theorem 43 (`REG-S1B-3` — `recordSetInPlace` mismatched nominal record bypass):**
    `HeapBalanced` mathematically REFUTES updating a `User = { name : String }` via
    `recordSetInPlace` tagged with `"IntBox"` (`{ x : Int }`) to bypass field-drop checking! -/
theorem heapBalanced_rejects_recordSetInPlace_nominal_mismatch :
    let userRec : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let intBoxRec : MonoRecord :=
      { monoName := "IntBox", baseName := "IntBox", fields := [("x", .int)] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadSetNominal", exports := []
      , adts := [], records := [userRec, intBoxRec], foreigns := [], functions := [], closures := [] }
    let badBody : CoreExpr :=
      .recordSetInPlace (.var "u" (.record "User")) "IntBox" 0 (.intLit 42) (.record "User")
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["u"] SlotState.empty badBody H_out S_out P_out := by
  intro userRec intBoxRec prog badBody ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [badBody] at hHB
  cases hHB with
  | recordSetInPlace hSet =>
    rcases hSet with ⟨_, hTyEq, _, _, _, _, _⟩
    simp at hTyEq

/-- **Falsification Theorem 44 (`REG-S1B-4` — `projFieldIsDeclaredBorrow` nominal & cross-tag guards):**
    `HeapBalanced` mathematically REFUTES BOTH (a) projecting `"View"` through `"User"` to drop
    its borrowed field and (b) projecting tag 0 of `Mixed = Owned String | Borrowed (&String)`
    to drop field 0 (which may hold a borrowed `&String` on untyped Core IR)! -/
theorem heapBalanced_rejects_proj_nominal_and_crosstag_borrow_drop :
    let viewRec : MonoRecord :=
      { monoName := "View", baseName := "View", fields := [("text", .borrow .string)] }
    let userRec : MonoRecord :=
      { monoName := "User", baseName := "User", fields := [("name", .string)] }
    let mixedAdt : MonoAdt :=
      { monoName := "Mixed", baseName := "Mixed", repr := .unboxedTagged
      , ctors := [{ name := "Owned", tag := 0, fields := [.string] }
                , { name := "Borrowed", tag := 1, fields := [.borrow .string] }] }
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadProjGuard", exports := []
      , adts := [mixedAdt], records := [viewRec, userRec], foreigns := [], functions := [], closures := [] }
    let badNominal : CoreExpr :=
      .letVal "_p" (.borrow .string) (.recordProj (.var "v" (.record "View")) "User" 0 (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "_p" (.borrow .string)) .string)
          (.freeShallow (.var "v" (.record "View"))))
    let badCrossTag : CoreExpr :=
      .letVal "_p" (.borrow .string) (.ctorProj (.var "x" (.adt "Mixed")) "Mixed" 0 0 (.borrow .string))
        (.letVal "_d" .unit (.dropVal (.var "_p" (.borrow .string)) .string)
          (.freeShallow (.var "x" (.adt "Mixed"))))
    (¬ ∃ H_out S_out P_out, HeapBalanced prog ["v"] SlotState.empty badNominal H_out S_out P_out) ∧
    (¬ ∃ H_out S_out P_out, HeapBalanced prog ["x"] SlotState.empty badCrossTag H_out S_out P_out) := by
  intro viewRec userRec mixedAdt prog badNominal badCrossTag
  constructor
  · intro ⟨H_out, S_out, P_out, hHB⟩
    dsimp only [badNominal] at hHB
    cases hHB with
    | letVal hP _ _ hR1 =>
      cases hP
      have hF : projFieldIsDeclaredBorrow prog (.var "v" (.record "View")) (some "User") (.record 0) = true := rfl
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets,
                 normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
      cases hR1 with
      | letVal hD _ _ _ =>
        cases hD with
        | dropVal hCD =>
          rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, hCC, _, _, _, _⟩⟩
          · cases hNB
          · simp at hcIn; subst hcIn; cases hCC
  · intro ⟨H_out, S_out, P_out, hHB⟩
    dsimp only [badCrossTag] at hHB
    cases hHB with
    | letVal hP _ _ hR1 =>
      cases hP
      have hF : projFieldIsDeclaredBorrow prog (.var "x" (.adt "Mixed")) (some "Mixed") (.ctor 0 0) = true := rfl
      simp only [CoreProgram.needsDrop, tyNeedsDrop, tyNeedsDrop.go, Bool.false_eq_true,
                 ↓reduceIte, bindSlotProv, projProv, hF, storedSlotsOf, resolveSlotTargets,
                 normalizeProv, List.append_nil, Ty.isBorrow, SlotState.empty] at hR1
      cases hR1 with
      | letVal hD _ _ _ =>
        cases hD with
        | dropVal hCD =>
          rcases hCD with ⟨hNB, _, _, _, _⟩ | ⟨_, _, ⟨c, hcIn, _, hCC, _, _, _, _⟩⟩
          · cases hNB
          · simp at hcIn; subst hcIn; cases hCC

/-! ### 7. Checked Pass End-to-End Preservation, Depth Rejection, & Stage 5–7 `.primCall`/`.arraySwap` Safety -/

/-- **End-to-End `evalMain` Semantic Preservation for Fail-Closed `insertProgramDropsChecked`:**
    Directly connects the compiler's fail-closed drop pass entry point (`insertProgramDropsChecked`)
    to exact operational preservation under `Eval.evalMain`. -/
theorem insertProgramDropsChecked_preserves_evalMain (prog prog' : CoreProgram)
    (hProg : ProgramNoReservedNames prog)
    (hOk : insertProgramDropsChecked prog = .ok prog')
    (budget : Nat) (res : EvalResult) (hNe : res ≠ .outOfSteps)
    (hMain : evalMain prog budget = res) :
    ∃ b', evalMain prog' b' = res := by
  have hEq := (insertProgramDropsChecked_ok_sound prog prog' hOk).1
  rw [hEq]
  exact insertProgramDrops_preserves_evalMain prog hProg budget res hNe hMain

/-- Fail-closed rejection: if any user function has `coreExprDepth > 8192`,
    `insertProgramDropsChecked` MUST return `.error` (never silently truncate drops). -/
theorem insertProgramDropsChecked_rejects_deep_fn (prog : CoreProgram) (fn : CoreFn)
    (hMem : fn ∈ prog.functions) (hUser : fn.isCompilerGenerated = false)
    (hDeep : coreExprDepth fn.body > 8192) :
    ∃ msg, insertProgramDropsChecked prog = .error msg := by
  unfold insertProgramDropsChecked
  cases hFind : prog.functions.find? (fun f => !f.isCompilerGenerated && decide (coreExprDepth f.body > 8192)) with
  | some badFn => exact ⟨_, rfl⟩
  | none =>
    have hFalse := List.find?_eq_none.mp hFind fn hMem
    simp [hUser, hDeep] at hFalse

/-- Fail-closed rejection: if any closure has `coreExprDepth > 8192`,
    `insertProgramDropsChecked` MUST return `.error`. -/
theorem insertProgramDropsChecked_rejects_deep_clo (prog : CoreProgram) (clo : CoreClosureFn)
    (hMem : clo ∈ prog.closures) (hDeep : coreExprDepth clo.body > 8192) :
    ∃ msg, insertProgramDropsChecked prog = .error msg := by
  unfold insertProgramDropsChecked
  cases hFns : prog.functions.find? (fun f => !f.isCompilerGenerated && decide (coreExprDepth f.body > 8192)) with
  | some _ => exact ⟨_, rfl⟩
  | none =>
    cases hClos : prog.closures.find? (fun c => decide (coreExprDepth c.body > 8192)) with
    | some _ => exact ⟨_, rfl⟩
    | none =>
      have hFalse := List.find?_eq_none.mp hClos clo hMem
      simp [hDeep] at hFalse

/-- **Stage 5–7 Falsification Witness (`.primCall` Double-Move):**
    `HeapBalanced` mathematically refutes passing the same owned `SlotMap` (or `Array`) handle
    twice to a `.primCall` (preventing double-free / aliasing mutation). -/
theorem heapBalanced_rejects_primCall_double_move :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadPrimDoubleMove", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let bad : CoreExpr :=
      .primCall .parJoin [.var "f" (.fn [.unit] .int), .var "f" (.fn [.unit] .int)] (.tuple [.int, .int])
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["f"] SlotState.empty bad H_out S_out P_out := by
  intro prog bad ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [bad] at hHB
  cases hHB with
  | primCall hCons =>
    rcases hCons with ⟨hSeq, _⟩
    cases hSeq with
    | cons h1 hRest =>
      rcases h1 with ⟨_, _, hMove1⟩
      have hDrop : prog.needsDrop (.fn [.unit] .int) = true := rfl
      simp only [hDrop, ↓reduceIte] at hMove1
      rcases hMove1 with ⟨_, _, hEq1⟩
      cases hRest with
      | cons h2 _ =>
        rcases h2 with ⟨_, _, hMove2⟩
        simp only [hDrop, ↓reduceIte, hEq1] at hMove2
        rcases hMove2 with ⟨hIn2, _, _⟩
        simp at hIn2

/-- **Stage 7 Falsification Witness (`.arraySwap` Use-After-Move):**
    `HeapBalanced` mathematically refutes invoking `.arraySwap` on an already-consumed array handle. -/
theorem heapBalanced_rejects_arraySwap_after_move :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BadArraySwap", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let bad : CoreExpr :=
      .letVal "a2" (.array .int) (.arraySwap (.var "a" (.array .int)) (.intLit 0) (.intLit 1) .int)
        (.arraySwap (.var "a" (.array .int)) (.intLit 0) (.intLit 1) .int)
    ¬ ∃ H_out S_out P_out, HeapBalanced prog ["a"] SlotState.empty bad H_out S_out P_out := by
  intro prog bad ⟨H_out, S_out, P_out, hHB⟩
  dsimp only [bad] at hHB
  cases hHB with
  | letVal hS1 _ _ hBody =>
    cases hS1 with
    | arraySwap hC1 _ _ _ _ =>
      have hDrop : prog.needsDrop (.array .int) = true := rfl
      rcases hC1 with ⟨_, _, hMove1⟩
      simp only [hDrop, ↓reduceIte] at hMove1
      rcases hMove1 with ⟨_, _, hEq1⟩
      rw [hEq1] at hBody
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                 List.filter_nil, hDrop] at hBody
      cases hBody with
      | arraySwap hC2 _ _ _ _ =>
        rcases hC2 with ⟨_, _, hMove2⟩
        simp only [hDrop, ↓reduceIte] at hMove2
        rcases hMove2 with ⟨hIn2, _, _⟩
        simp at hIn2

private theorem notRetName_of_head_ne_underscore {s : String} (h : s.toList.head? ≠ some '_') :
    notRetName s := by
  intro ⟨k, hk⟩
  apply h
  rw [hk]
  rfl

/-- **Stage 7 Positive Witness (`.arraySwap` + `.primCall .slotMapUpdate`):**
    Proves that realistic functions performing `.arraySwap` and `.primCall .slotMapUpdate`
    both satisfy `AffineValid` and compile via `insertFnDrops_zero_leak_zero_double_free`
    to zero-leak, zero-double-free `HeapBalanced` bodies! -/
theorem affineValid_stage7_arraySwap_and_slotMapUpdate_witness :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "Stage7Witness", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let swapFn : CoreFn :=
      { name := "swap01", params := [("a", .array .int), ("i", .int), ("j", .int)]
      , retTy := .array .int
      , body := .arraySwap (.var "a" (.array .int)) (.var "i" .int) (.var "j" .int) .int }
    let updFn : CoreFn :=
      { name := "upd", params := [("m", .slotMap .int), ("id", .slotId .int), ("f", .fn [.int] .int)]
      , retTy := .tuple [.slotMap .int, .bool]
      , body := .primCall .slotMapUpdate
          [.var "m" (.slotMap .int), .var "id" (.slotId .int), .var "f" (.fn [.int] .int)]
          (.tuple [.slotMap .int, .bool]) }
    (∃ S_out P_out, HeapBalanced prog ["a"] SlotState.empty (insertFnDrops prog swapFn).body [] S_out P_out) ∧
    (∃ S_out P_out, HeapBalanced prog ["f", "m"] SlotState.empty (insertFnDrops prog updFn).body [] S_out P_out) := by
  intro prog swapFn updFn
  have hSwapLive : (swapFn.params.filter (fun (_, t) => prog.needsDrop t)).reverse = [("a", .array .int)] := rfl
  have hUpdLive : (updFn.params.filter (fun (_, t) => prog.needsDrop t)).reverse = [("f", .fn [.int] .int), ("m", .slotMap .int)] := rfl
  constructor
  · have hW := insertFnDrops_zero_leak_zero_double_free prog swapFn SlotState.empty SlotProv.opaque
      rfl (by decide) (by decide)
      (by
        intro n hn
        have hEq : n = "a" := by
          have : (swapFn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst = ["a"] := rfl
          rw [this] at hn; simpa using hn
        subst hEq; exact notRetName_of_head_ne_underscore (by decide))
      (by intro _ _ _ h; cases h)
      rfl
      (by
        rw [hSwapLive]
        have hCB : carriedBorrowProv prog ["a"] SlotState.empty (.array .int) [.var "a" (.array .int)] = SlotProv.opaque := rfl
        have hC1 : consumeAtom prog [("a", .array .int)] (.var "a" (.array .int)) = [] := rfl
        have hDropA : prog.needsDrop (.array .int) = true := rfl
        have hDropI : prog.needsDrop .int = false := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, rfl, hCB.symm⟩
        · rw [hC1]
          refine ⟨(fun _ h => by cases h),
                  (fun o p cc h => by
                    have hB : (borrowProv ["a"] SlotState.empty (.var "a" (.array .int))).origins = [("a", [], false)] := rfl
                    rw [List.map_cons, List.map_nil, hB] at h
                    cases h with | head => rfl | tail _ h2 => cases h2), ?_⟩
          simp only [hDropA, ↓reduceIte]
          exact ⟨List.Mem.head _, (fun _ h => by cases h), rfl⟩
        · exact ⟨(fun _ h => by cases h), (fun h => by rw [hDropI] at h; cases h)⟩
        · exact ⟨(fun _ h => by cases h), (fun h => by rw [hDropI] at h; cases h)⟩
        · intro _ _ _ h; cases h
        · intro _ _ _ h; cases h)
    rw [hSwapLive] at hW
    exact ⟨_, _, hW⟩
  · have hW := insertFnDrops_zero_leak_zero_double_free prog updFn SlotState.empty SlotProv.opaque
      rfl (by decide) (by decide)
      (by
        intro n hn
        have hEq : n = "m" ∨ n = "f" := by
          have : (updFn.params.filter (fun (_, t) => prog.needsDrop t)).map Prod.fst = ["m", "f"] := rfl
          rw [this] at hn; simpa using hn
        rcases hEq with rfl | rfl <;> exact notRetName_of_head_ne_underscore (by decide))
      (by intro _ _ _ h; cases h)
      rfl
      (by
        rw [hUpdLive]
        have hCA : consumeAtoms prog [("f", .fn [.int] .int), ("m", .slotMap .int)]
            [.var "m" (.slotMap .int), .var "id" (.slotId .int), .var "f" (.fn [.int] .int)] = [] := rfl
        have hDropM : prog.needsDrop (.slotMap .int) = true := rfl
        have hDropId : prog.needsDrop (.slotId .int) = false := rfl
        have hDropF : prog.needsDrop (.fn [.int] .int) = true := rfl
        refine ⟨?_, rfl, rfl⟩
        rw [hCA]
        refine ⟨?_, ?_⟩
        · refine HeapConsumeAtomsSeq.cons (H1 := ["f"])
            ⟨(fun _ h => by cases h),
             (fun o p cc h => by
               have hB : (borrowProv ["f", "m"] SlotState.empty (.var "m" (.slotMap .int))).origins = [("m", [], false)] := rfl
               rw [List.map_cons, List.map_cons, List.map_nil, hB] at h
               cases h with | head => rfl | tail _ h2 => cases h2),
             (by simp only [hDropM, ↓reduceIte]; exact ⟨List.Mem.tail _ (List.Mem.head _), (fun _ h => by cases h), rfl⟩)⟩ ?_
          refine HeapConsumeAtomsSeq.cons (H1 := ["f"])
            ⟨(fun _ h => by cases h),
             (fun o p cc h => by
               have hB : (borrowProv ["f"] SlotState.empty (.var "id" (.slotId .int))).origins = [] := rfl
               rw [hB] at h; cases h),
             (by simp only [hDropId, Bool.false_eq_true, ↓reduceIte])⟩ ?_
          refine HeapConsumeAtomsSeq.cons (H1 := [])
            ⟨(fun _ h => by cases h),
             (fun o p cc h => by
               have hB : (borrowProv ["f"] SlotState.empty (.var "f" (.fn [.int] .int))).origins = [("f", [], false)] := rfl
               rw [hB] at h
               cases h with | head => rfl | tail _ h2 => cases h2),
             (by simp only [hDropF, ↓reduceIte]; exact ⟨List.Mem.head _, (fun _ h => by cases h), rfl⟩)⟩
            HeapConsumeAtomsSeq.nil
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha1
          · intro h; exact absurd h (by decide)
          · rcases List.mem_cons.mp ha1 with rfl | ha2
            · intro _ o p cc h
              have hEmpty : (borrowProv ["f", "m"] SlotState.empty (.var "id" (.slotId .int))).origins = [] := rfl
              rw [List.map_cons, List.map_cons, List.map_nil, hEmpty] at h
              cases h
            · rcases List.mem_cons.mp ha2 with rfl | ha3
              · intro h; exact absurd h (by decide)
              · cases ha3)
    rw [hUpdLive] at hW
    exact ⟨_, _, hW⟩

/-! ### 8. Formal Verification of Early / Pre-Tail-Call Drop Hoisting (`hoistEarlyDropsProgram`) -/

/-! #### 8a. Unconditional Type Preservation -/

mutual
  private theorem ty_beqList_eq : ∀ (xs ys : List Ty), Ty.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | a :: as, b :: bs, h => by
      simp only [Ty.beqList, Bool.and_eq_true] at h
      rw [ty_beq_eq a b h.1, ty_beqList_eq as bs h.2]
    | [], _ :: _, h | _ :: _, [], h => by cases h

  private theorem ty_beq_eq (a b : Ty) (h : Ty.beq a b = true) : a = b := by
    unfold Ty.beq at h
    split at h <;> first
      | rfl
      | cases h
      | (congr 1; exact ty_beq_eq _ _ h)
      | (simp only [Bool.and_eq_true] at h; congr 1; exact ty_beq_eq _ _ h.1; exact ty_beq_eq _ _ h.2)
      | (congr 1; exact beq_iff_eq.mp h)
      | (congr 1; exact ty_beqList_eq _ _ h)
      | (simp only [Bool.and_eq_true] at h; congr 1; exact ty_beqList_eq _ _ h.1; exact ty_beq_eq _ _ h.2)
end

private theorem ty_eq_of_beq (a b : Ty) (h : (a == b) = true) : a = b :=
  ty_beq_eq a b h

private theorem pushSingleDrop_letVal_other (prog : CoreProgram) (drpName d : String) (dty : Ty)
    (tainted : List String) (v : String) (vty : Ty) (rhs body : CoreExpr)
    (hNotDiv : exprDiverges (.letVal v vty rhs body) = false)
    (hNotDrop : ¬∃ target targetTy, vty = .unit ∧ rhs = .dropVal target targetTy) :
    pushSingleDrop prog drpName d dty tainted (.letVal v vty rhs body) =
      (if !exprUsesAny tainted rhs && !exprUsesAny tainted body then
        some (.letVal drpName .unit (.dropVal (.var d dty) dty) (.letVal v vty rhs body))
      else if v == d || v == drpName then none
      else if exprUsesAny tainted rhs && exprHasBorrowSink prog rhs then none
      else
        let tainted' :=
          if exprUsesAny tainted rhs && tyMayCarryBorrow prog vty then v :: tainted
          else tainted.filter (· != v)
        match pushSingleDrop prog drpName d dty tainted' body with
        | some body' => some (.letVal v vty rhs body')
        | none => none) := by
  rw [pushSingleDrop]
  · simp only [hNotDiv, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro target targetTy h1 h2
    exact hNotDrop ⟨target, targetTy, h1, h2⟩

theorem pushSingleDrop_ty (prog : CoreProgram) (drpName d : String) (dty : Ty)
    (tainted : List String) (e e' : CoreExpr)
    (h : pushSingleDrop prog drpName d dty tainted e = some e') :
    e'.ty = e.ty := by
  cases hDiv : exprDiverges e with
  | true =>
    unfold pushSingleDrop at h
    simp only [hDiv, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
  | false =>
    cases e with
    | letVal v vty rhs body =>
      by_cases hDL : ∃ target targetTy, vty = .unit ∧ rhs = .dropVal target targetTy
      · rcases hDL with ⟨target, targetTy, rfl, rfl⟩
        unfold pushSingleDrop at h
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · split at h
          · rename_i body' hRec
            injection h with hEq; subst hEq
            exact pushSingleDrop_ty prog drpName d dty (tainted.filter (· != v)) body body' hRec
          · cases h
      · rw [pushSingleDrop_letVal_other prog drpName d dty tainted v vty rhs body hDiv hDL] at h
        split at h
        · injection h with hEq; subst hEq; rfl
        · split at h
          · cases h
          · split at h
            · cases h
            · cases hRec : pushSingleDrop prog drpName d dty
                (if exprUsesAny tainted rhs && tyMayCarryBorrow prog vty then v :: tainted
                 else tainted.filter (· != v)) body with
              | some body' =>
                dsimp only at h
                rw [hRec] at h
                injection h with hEq; subst hEq
                exact pushSingleDrop_ty prog drpName d dty _ body body' hRec
              | none =>
                dsimp only at h
                rw [hRec] at h
                cases h
    | caseBool s t f resTy =>
      unfold pushSingleDrop at h
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · injection h with hEq; subst hEq; rfl
      · split at h
        · injection h with hEq; subst hEq; rfl
        · dsimp only [bind, Option.bind] at h
          cases ht : pushSingleDrop prog drpName d dty tainted t with
          | none => rw [ht] at h; cases h
          | some t' =>
            rw [ht] at h
            cases hf : pushSingleDrop prog drpName d dty tainted f with
            | none => rw [hf] at h; cases h
            | some f' =>
              rw [hf] at h
              injection h with hEq; subst hEq; rfl
    | caseInt s brs defBr resTy =>
      unfold pushSingleDrop at h
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · injection h with hEq; subst hEq; rfl
      · split at h
        · injection h with hEq; subst hEq; rfl
        · dsimp only [bind, Option.bind] at h
          cases hbrs : pushDropBranches prog drpName d dty tainted brs with
          | none => rw [hbrs] at h; cases h
          | some brs' =>
            rw [hbrs] at h
            cases hdef : pushSingleDrop prog drpName d dty tainted defBr with
            | none => rw [hdef] at h; cases h
            | some defBr' =>
              rw [hdef] at h
              injection h with hEq; subst hEq; rfl
    | atom a =>
      unfold pushSingleDrop at h
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> (injection h with hEq; subst hEq; rfl)
    | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
    | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
    | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
    | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
      unfold pushSingleDrop at h
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> (injection h with hEq; subst hEq; rfl)
termination_by sizeOf e

theorem hoistDropList_ty (prog : CoreProgram) (rhs : CoreExpr) (drops : List (String × String × Ty)) :
    (hoistDropList prog rhs drops).1.ty = rhs.ty := by
  induction drops generalizing rhs with
  | nil => rfl
  | cons tr rest ih =>
    rcases tr with ⟨drpName, d, dty⟩
    unfold hoistDropList
    dsimp only
    split
    · rename_i rhs' hMatch
      split at hMatch
      · have hTy := pushSingleDrop_ty prog drpName d dty [d] rhs rhs' hMatch
        rw [ih rhs', hTy]
      · cases hMatch
    · exact ih rhs

theorem rebuildDropTail_ty (retName : String) (retTy : Ty) (drops : List (String × String × Ty)) :
    (rebuildDropTail retName retTy drops).ty = retTy := by
  induction drops with
  | nil => rfl
  | cons tr rest ih =>
    rcases tr with ⟨drpName, d, dty⟩
    simpa [rebuildDropTail, CoreExpr.ty] using ih

theorem extractDropTail_ty (retName : String) (retTy : Ty) (body : CoreExpr)
    (drops : List (String × String × Ty))
    (h : extractDropTail retName retTy body = some drops) :
    body.ty = retTy := by
  cases body with
  | atom a =>
    cases a with
    | var v vty =>
      unfold extractDropTail at h
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        simp only [CoreExpr.ty, Atom.ty]
        exact ty_eq_of_beq vty retTy hCond.2
      · cases h
    | _ => simp [extractDropTail] at h
  | letVal drpName ty rhs rest =>
    cases ty with
    | unit =>
      cases rhs with
      | dropVal target dty' =>
        cases target with
        | var d dty =>
          unfold extractDropTail at h
          split at h
          · cases hExt : extractDropTail retName retTy rest with
            | none => simp [hExt] at h
            | some more => exact extractDropTail_ty retName retTy rest more hExt
          · cases h
        | _ => simp [extractDropTail] at h
      | _ => simp [extractDropTail] at h
    | _ => simp [extractDropTail] at h
  | _ => simp [extractDropTail] at h
termination_by sizeOf body

/-- **Unconditional Type Preservation of `hoistEarlyDropsExpr`:**
    Early / pre-tail-call drop hoisting preserves `CoreExpr.ty` on every expression. -/
theorem hoistEarlyDropsExpr_ty (prog : CoreProgram) (e : CoreExpr) :
    (hoistEarlyDropsExpr prog e).ty = e.ty := by
  cases e with
  | letVal name ty rhs body =>
    unfold hoistEarlyDropsExpr
    dsimp only
    have hBodyTy : (hoistEarlyDropsExpr prog body).ty = body.ty := hoistEarlyDropsExpr_ty prog body
    cases hExt : extractDropTail name ty (hoistEarlyDropsExpr prog body) with
    | none =>
      simpa [CoreExpr.ty] using hBodyTy
    | some drops =>
      have hTailTy : (hoistEarlyDropsExpr prog body).ty = ty :=
        extractDropTail_ty name ty _ drops hExt
      dsimp only
      split
      · simpa [CoreExpr.ty] using hBodyTy
      · rename_i hNotSkip
        simp only [Bool.or_eq_true, not_or] at hNotSkip
        have hBeq : ((hoistEarlyDropsExpr prog rhs).ty == ty) = true := by
          cases hB : ((hoistEarlyDropsExpr prog rhs).ty == ty)
          · exfalso; apply hNotSkip.2; simp [bne, hB]
          · rfl
        have hRhsEq : (hoistEarlyDropsExpr prog rhs).ty = ty := ty_eq_of_beq _ _ hBeq
        split
        · simp only [CoreExpr.ty]
          rw [hoistDropList_ty prog _ drops, hRhsEq, ← hTailTy, hBodyTy]
        · simp only [CoreExpr.ty]
          rw [rebuildDropTail_ty, ← hTailTy, hBodyTy]
  | caseBool _ _ _ _ => rfl
  | caseInt _ _ _ _ => rfl
  | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
  | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
  | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
  | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
  | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ => rfl
termination_by sizeOf e

/-! #### 8b. Syntactic Divergence Soundness (`exprDiverges`) -/

private theorem findIntBranch_branchesDiverge {n : Int} {brs : List (Int × CoreExpr)} {br : CoreExpr}
    (hDiv : branchesDiverge brs = true) (hFind : findIntBranch n brs = some br) :
    exprDiverges br = true := by
  induction brs with
  | nil => simp [findIntBranch] at hFind
  | cons kv rest ih =>
    rcases kv with ⟨k, b⟩
    simp only [branchesDiverge, Bool.and_eq_true] at hDiv
    unfold findIntBranch at hFind
    split at hFind
    · injection hFind with hEq; subst hEq; exact hDiv.1
    · exact ih hDiv.2 hFind

/-- Any expression flagged by `exprDiverges` can NEVER evaluate to `.ok v`. -/
theorem exprDiverges_never_ok (e : CoreExpr) (hDiv : exprDiverges e = true) :
    ∀ b prog env v, evalExpr b prog env e ≠ .ok v := by
  intro b
  induction b generalizing e with
  | zero =>
    intro prog env v hEval
    simp [evalExpr] at hEval
  | succ b' ih =>
    intro prog env v hEval
    cases e with
    | trap _ _ => simp [evalExpr] at hEval
    | letVal name ty rhs body =>
      simp only [exprDiverges, Bool.or_eq_true] at hDiv
      simp only [evalExpr] at hEval
      cases hR : evalExpr b' prog env rhs with
      | ok vr =>
        simp only [hR] at hEval
        rcases hDiv with hRDiv | hBDiv
        · exact ih rhs hRDiv prog env vr hR
        · exact ih body hBDiv prog ((name, vr) :: env) v hEval
      | trap _ | outOfSteps | internalError _ =>
        simp [hR] at hEval
    | caseBool s t f resTy =>
      simp only [exprDiverges, Bool.and_eq_true] at hDiv
      simp only [evalExpr] at hEval
      cases hs : evalAtom env s with
      | ok sv =>
        cases sv with
        | bool bv =>
          cases bv with
          | true => simp only [hs] at hEval; exact ih t hDiv.1 prog env v hEval
          | false => simp only [hs] at hEval; exact ih f hDiv.2 prog env v hEval
        | _ => simp [hs] at hEval
      | trap _ | outOfSteps | internalError _ => simp [hs] at hEval
    | caseInt s brs defBr resTy =>
      simp only [exprDiverges, Bool.and_eq_true] at hDiv
      simp only [evalExpr] at hEval
      cases hs : evalAtom env s with
      | ok sv =>
        cases sv with
        | int n =>
          simp only [hs] at hEval
          cases hf : findIntBranch n brs with
          | some br =>
            simp only [hf] at hEval
            exact ih br (findIntBranch_branchesDiverge hDiv.1 hf) prog env v hEval
          | none =>
            simp only [hf] at hEval
            exact ih defBr hDiv.2 prog env v hEval
        | _ => simp [hs] at hEval
      | trap _ | outOfSteps | internalError _ => simp [hs] at hEval
    | _ => simp [exprDiverges] at hDiv

/-! #### 8c. Exact Free-Variable Invariance (`exprUsesAny`) -/

private theorem evalAtom_congr_used {env1 env2 : ValEnv} {a : Atom}
    (h : ∀ k, atomUsesAny [k] a = true → lookupVal k env1 = lookupVal k env2) :
    evalAtom env1 a = evalAtom env2 a := by
  cases a with
  | var n ty =>
    have hUse : atomUsesAny [n] (.var n ty) = true := by simp [atomUsesAny]
    simp only [evalAtom, h n hUse]
  | _ => rfl

private theorem evalAtoms_congr_used {env1 env2 : ValEnv} {args : List Atom} {acc : List Val}
    (h : ∀ k, args.any (atomUsesAny [k]) = true → lookupVal k env1 = lookupVal k env2) :
    evalAtoms env1 args acc = evalAtoms env2 args acc := by
  induction args generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    unfold evalAtoms
    have ha : evalAtom env1 a = evalAtom env2 a :=
      evalAtom_congr_used (fun k hk => h k (by simp [hk]))
    rw [ha]
    cases evalAtom env2 a with
    | ok v => exact ih (fun k hk => h k (by simp [hk]))
    | trap _ | outOfSteps | internalError _ => rfl

private theorem findIntBranch_branchesUseAny {vars : List String} {n : Int}
    {brs : List (Int × CoreExpr)} {br : CoreExpr}
    (hFind : findIntBranch n brs = some br) (hUse : exprUsesAny vars br = true) :
    branchesUseAny vars brs = true := by
  induction brs with
  | nil => simp [findIntBranch] at hFind
  | cons kv rest ih =>
    rcases kv with ⟨k, b⟩
    unfold findIntBranch at hFind
    split at hFind
    · injection hFind with hEq; subst hEq
      simp [branchesUseAny, hUse]
    · simp [branchesUseAny, ih hFind]

/-- **Exact Free-Variable Congruence:** Two environments agreeing on every free variable
    reported by `exprUsesAny [k] e = true` evaluate `e` identically (respecting `letVal` shadowing). -/
theorem evalExpr_env_congr_used (b : Nat) (prog : CoreProgram) {env1 env2 : ValEnv} {e : CoreExpr}
    (hEnv : ∀ k, exprUsesAny [k] e = true → lookupVal k env1 = lookupVal k env2) :
    evalExpr b prog env1 e = evalExpr b prog env2 e := by
  induction b generalizing env1 env2 e with
  | zero => rfl
  | succ b' ih =>
    cases e with
    | atom a =>
      exact evalAtom_congr_used (fun k hk => hEnv k hk)
    | stringLit _ | callForeign _ _ _ | trap _ _ => rfl
    | unary op a ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | binary op l r ty =>
      have hl := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := l) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have hr := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := r) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      simp only [evalExpr, hl, hr]
    | callDirect fn args ty =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := args) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | primCall op args ty =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := args) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | makeClosure clo caps ty =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := caps) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | callClosure cal args ty =>
      have hc := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := cal) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := args) (acc := []) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      simp only [evalExpr, hc, ha]
    | makeTuple es ty =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := es) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | tupleProj t idx ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | makeRecord mn fs ty =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := fs) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | recordProj t mn idx ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | recordSetInPlace t mn idx v ty =>
      have ht := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := t) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have hv := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := v) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      simp only [evalExpr, ht, hv]
    | makeCtor mn tag fs ty =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := fs) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | ctorTag t mn =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | ctorProj t mn tag idx ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | makeArray es et =>
      have ha := evalAtoms_congr_used (env1 := env1) (env2 := env2) (args := es) (acc := []) (fun k hk => hEnv k hk)
      simp only [evalExpr, ha]
    | arraySet a i v et =>
      have ha := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := a) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have hi := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := i) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have hv := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := v) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      simp only [evalExpr, ha, hi, hv]
    | arraySwap a i j et =>
      have ha := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := a) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have hi := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := i) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      have hj := evalAtom_congr_used (env1 := env1) (env2 := env2) (a := j) (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      simp only [evalExpr, ha, hi, hj]
    | borrowVal t ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | takeOwned t ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | cloneVal t ty =>
      simp only [evalExpr, evalAtom_congr_used (fun k hk => hEnv k hk)]
    | dropVal _ _ | freeShallow _ => rfl
    | letVal v vty rhs body =>
      simp only [evalExpr]
      have hRhs : evalExpr b' prog env1 rhs = evalExpr b' prog env2 rhs :=
        ih (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      rw [hRhs]
      cases evalExpr b' prog env2 rhs with
      | ok vr =>
        apply ih
        intro k hk
        unfold lookupVal
        by_cases hkv : (v == k) = true
        · simp [hkv]
        · simp only [hkv, Bool.false_eq_true, ↓reduceIte]
          have hne : (k != v) = true := by
            simp only [bne_iff_ne]
            intro heq; apply hkv; simp [heq]
          exact hEnv k (by simp [exprUsesAny, hne, hk])
      | trap _ | outOfSteps | internalError _ => rfl
    | caseBool s t f resTy =>
      simp only [evalExpr]
      have hs : evalAtom env1 s = evalAtom env2 s :=
        evalAtom_congr_used (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      rw [hs]
      cases evalAtom env2 s with
      | ok sv =>
        cases sv with
        | bool bv =>
          cases bv with
          | true => exact ih (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
          | false => exact ih (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
        | _ => rfl
      | trap _ | outOfSteps | internalError _ => rfl
    | caseInt s brs defBr resTy =>
      simp only [evalExpr]
      have hs : evalAtom env1 s = evalAtom env2 s :=
        evalAtom_congr_used (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
      rw [hs]
      cases evalAtom env2 s with
      | ok sv =>
        cases sv with
        | int n =>
          dsimp only
          cases hf : findIntBranch n brs with
          | some br =>
            exact ih (fun k hk => hEnv k (by
              have hBrs := findIntBranch_branchesUseAny hf hk
              simp [exprUsesAny, hBrs]))
          | none =>
            exact ih (fun k hk => hEnv k (by simp [exprUsesAny, hk]))
        | _ => rfl
      | trap _ | outOfSteps | internalError _ => rfl

theorem evalExpr_cons_unused (b : Nat) (prog : CoreProgram) (u : String) (v : Val)
    (env : ValEnv) (e : CoreExpr) (hUnused : exprUsesAny [u] e = false) :
    evalExpr b prog ((u, v) :: env) e = evalExpr b prog env e := by
  apply evalExpr_env_congr_used
  intro k hk
  have hne : u ≠ k := by
    intro heq; subst heq; rw [hUnused] at hk; cases hk
  simp [lookupVal, beq_false_of_ne hne]

private theorem atomUsesAny_mono {vs1 vs2 : List String} {a : Atom}
    (hSub : ∀ x, x ∈ vs1 → x ∈ vs2) (h : atomUsesAny vs1 a = true) :
    atomUsesAny vs2 a = true := by
  cases a with
  | var n _ =>
    simp only [atomUsesAny, List.contains_iff_mem] at h ⊢
    exact hSub n h
  | _ => simp [atomUsesAny] at h

private theorem atoms_any_usesAny_mono {vs1 vs2 : List String} {args : List Atom}
    (hSub : ∀ x, x ∈ vs1 → x ∈ vs2) (h : args.any (atomUsesAny vs1) = true) :
    args.any (atomUsesAny vs2) = true := by
  simp only [List.any_eq_true] at h ⊢
  rcases h with ⟨a, ha, hu⟩
  exact ⟨a, ha, atomUsesAny_mono hSub hu⟩

mutual
  private theorem branchesUseAny_mono {vs1 vs2 : List String} {brs : List (Int × CoreExpr)}
      (hSub : ∀ x, x ∈ vs1 → x ∈ vs2) (h : branchesUseAny vs1 brs = true) :
      branchesUseAny vs2 brs = true := by
    cases brs with
    | nil => simp [branchesUseAny] at h
    | cons kv rest =>
      rcases kv with ⟨_, b⟩
      simp only [branchesUseAny, Bool.or_eq_true] at h ⊢
      rcases h with hb | hr
      · exact Or.inl (exprUsesAny_mono hSub hb)
      · exact Or.inr (branchesUseAny_mono hSub hr)

  private theorem exprUsesAny_mono {vs1 vs2 : List String} {e : CoreExpr}
      (hSub : ∀ x, x ∈ vs1 → x ∈ vs2) (h : exprUsesAny vs1 e = true) :
      exprUsesAny vs2 e = true := by
    cases e with
    | atom a | unary _ a _ | tupleProj a _ _ | recordProj a _ _ _ | ctorTag a _
    | ctorProj a _ _ _ _ | borrowVal a _ | takeOwned a _ | cloneVal a _ | dropVal a _ | freeShallow a =>
      exact atomUsesAny_mono hSub h
    | stringLit _ | trap _ _ => simp [exprUsesAny] at h
    | binary _ l r _ | recordSetInPlace l _ _ r _ =>
      simp only [exprUsesAny, Bool.or_eq_true] at h ⊢
      rcases h with hl | hr
      · exact Or.inl (atomUsesAny_mono hSub hl)
      · exact Or.inr (atomUsesAny_mono hSub hr)
    | callDirect _ args _ | callForeign _ args _ | primCall _ args _ | makeClosure _ args _
    | makeTuple args _ | makeRecord _ args _ | makeCtor _ _ args _ | makeArray args _ =>
      exact atoms_any_usesAny_mono hSub h
    | callClosure c args _ =>
      simp only [exprUsesAny, Bool.or_eq_true] at h ⊢
      rcases h with hc | ha
      · exact Or.inl (atomUsesAny_mono hSub hc)
      · exact Or.inr (atoms_any_usesAny_mono hSub ha)
    | arraySet a i v _ | arraySwap a i v _ =>
      simp only [exprUsesAny, Bool.or_eq_true] at h ⊢
      rcases h with (ha | hi) | hv
      · exact Or.inl (Or.inl (atomUsesAny_mono hSub ha))
      · exact Or.inl (Or.inr (atomUsesAny_mono hSub hi))
      · exact Or.inr (atomUsesAny_mono hSub hv)
    | letVal v _ rhs body =>
      simp only [exprUsesAny, Bool.or_eq_true] at h ⊢
      rcases h with hr | hb
      · exact Or.inl (exprUsesAny_mono hSub hr)
      · apply Or.inr
        apply exprUsesAny_mono _ hb
        intro x hx
        simp only [List.mem_filter] at hx ⊢
        exact ⟨hSub x hx.1, hx.2⟩
    | caseBool s t f _ =>
      simp only [exprUsesAny, Bool.or_eq_true] at h ⊢
      rcases h with (hs | ht) | hf
      · exact Or.inl (Or.inl (atomUsesAny_mono hSub hs))
      · exact Or.inl (Or.inr (exprUsesAny_mono hSub ht))
      · exact Or.inr (exprUsesAny_mono hSub hf)
    | caseInt s brs d _ =>
      simp only [exprUsesAny, Bool.or_eq_true] at h ⊢
      rcases h with (hs | hb) | hd
      · exact Or.inl (Or.inl (atomUsesAny_mono hSub hs))
      · exact Or.inl (Or.inr (branchesUseAny_mono hSub hb))
      · exact Or.inr (exprUsesAny_mono hSub hd)
end

private theorem exprUsesAny_left_false {a b : String} {e : CoreExpr}
    (h : exprUsesAny [a, b] e = false) : exprUsesAny [a] e = false := by
  cases hu : exprUsesAny [a] e with
  | false => rfl
  | true =>
    have h2 : exprUsesAny [a, b] e = true :=
      exprUsesAny_mono (fun x hx => by simp at hx ⊢; exact Or.inl hx) hu
    rw [h] at h2; cases h2

/-! #### 8d. Operational Preservation of `pushSingleDrop`, `hoistDropList`, and Drop Tails -/

private theorem ne_append_r (s : String) : s ≠ s!"{s}_r" := by
  intro hEq
  have hLen := congrArg (fun x => x.toList.length) hEq
  have hCat : (s!"{s}_r").toList = s.toList ++ ['_', 'r'] := by
    change (s ++ "_r").toList = _
    rw [String.toList_append]; rfl
  rw [hCat, List.length_append] at hLen
  simp at hLen

private theorem evalExpr_wrapLeaf_preserves (prog2 : CoreProgram) (drpName d : String) (dty : Ty)
    (b : Nat) (env : ValEnv) (e : CoreExpr) (res : EvalResult)
    (hNe : res ≠ .outOfSteps) (hEval : evalExpr b prog2 env e = res) :
    evalExpr (b + 3) prog2 env
      (.letVal s!"{drpName}_r" e.ty e
        (.letVal drpName .unit (.dropVal (.var d dty) dty)
          (.atom (.var s!"{drpName}_r" e.ty)))) = res := by
  change evalExpr ((b + 2) + 1) prog2 env _ = res
  rw [evalExpr]
  have hMono : evalExpr (b + 2) prog2 env e = res :=
    evalExpr_budget_monotone (by omega) hNe hEval
  rw [hMono]
  cases res with
  | trap _ | internalError _ => rfl
  | outOfSteps => exact absurd rfl hNe
  | ok v =>
    change evalExpr ((b + 1) + 1) prog2 _ _ = .ok v
    rw [evalExpr]
    have hDrop : evalExpr (b + 1) prog2 ((s!"{drpName}_r", v) :: env) (.dropVal (.var d dty) dty) = .ok .unit := rfl
    rw [hDrop]
    simp only [evalExpr, evalAtom, lookupVal]
    have hNeR : (drpName == s!"{drpName}_r") = false := beq_false_of_ne (ne_append_r drpName)
    simp [hNeR]

private theorem evalExpr_prependDrop_preserves (prog2 : CoreProgram) (drpName d : String) (dty : Ty)
    (b : Nat) (env : ValEnv) (e : CoreExpr) (res : EvalResult)
    (hUnused : exprUsesAny [drpName] e = false) (hNe : res ≠ .outOfSteps)
    (hEval : evalExpr b prog2 env e = res) :
    evalExpr (b + 2) prog2 env
      (.letVal drpName .unit (.dropVal (.var d dty) dty) e) = res := by
  change evalExpr ((b + 1) + 1) prog2 env _ = res
  rw [evalExpr]
  have hDrop : evalExpr (b + 1) prog2 env (.dropVal (.var d dty) dty) = .ok .unit := rfl
  rw [hDrop]; dsimp only
  rw [evalExpr_cons_unused (b + 1) prog2 drpName .unit env e hUnused]
  exact evalExpr_budget_monotone (by omega) hNe hEval

private theorem findIntBranch_pushDropBranches {prog : CoreProgram} {drpName d : String} {dty : Ty}
    {tainted : List String} {brs brs' : List (Int × CoreExpr)} {n : Int}
    (hPush : pushDropBranches prog drpName d dty tainted brs = some brs') :
    (∀ br, findIntBranch n brs = some br →
      ∃ br', findIntBranch n brs' = some br' ∧ pushSingleDrop prog drpName d dty tainted br = some br') ∧
    (findIntBranch n brs = none → findIntBranch n brs' = none) := by
  induction brs generalizing brs' with
  | nil =>
    simp only [pushDropBranches, Option.some.injEq] at hPush
    subst hPush
    exact ⟨fun _ h => by simp [findIntBranch] at h, fun _ => rfl⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, b⟩
    unfold pushDropBranches at hPush
    dsimp only [bind, Option.bind] at hPush
    cases hb : pushSingleDrop prog drpName d dty tainted b with
    | none => rw [hb] at hPush; cases hPush
    | some b' =>
      rw [hb] at hPush
      cases hr : pushDropBranches prog drpName d dty tainted rest with
      | none => rw [hr] at hPush; cases hPush
      | some rest' =>
        rw [hr] at hPush
        injection hPush with hEq; subst hEq
        rcases ih hr with ⟨ihSome, ihNone⟩
        constructor
        · intro br hFind
          unfold findIntBranch at hFind ⊢
          split at hFind
          · rename_i hk; simp only [hk, ↓reduceIte]
            injection hFind with hEq; subst hEq
            exact ⟨b', rfl, hb⟩
          · rename_i hk; simp only [hk]
            exact ihSome br hFind
        · intro hNone
          unfold findIntBranch at hNone ⊢
          split at hNone
          · cases hNone
          · rename_i hk; simp only [hk]
            exact ihNone hNone

/-- **Operational Preservation of `pushSingleDrop`:**
    Pushing a single drop `(drpName, d, dty)` down into `e` (where `drpName` is not free in `e`)
    preserves exact operational semantics (`EvalResult`) on every terminating or trapping run. -/
theorem evalExpr_pushSingleDrop_preserves (prog prog2 : CoreProgram) (drpName d : String) (dty : Ty)
    (b : Nat) :
    ∀ (tainted : List String) (env : ValEnv) (e e' : CoreExpr) (res : EvalResult),
      pushSingleDrop prog drpName d dty tainted e = some e' →
      exprUsesAny [drpName] e = false →
      res ≠ .outOfSteps →
      evalExpr b prog2 env e = res →
      ∃ b', evalExpr b' prog2 env e' = res := by
  induction b with
  | zero =>
    intro _ _ _ _ _ _ _ hNe hEval
    simp [evalExpr] at hEval
    exact absurd hEval.symm hNe
  | succ b' ih =>
    intro tainted env e e' res hPush hUnused hNe hEval
    cases hDiv : exprDiverges e with
    | true =>
      unfold pushSingleDrop at hPush
      simp only [hDiv, ↓reduceIte, Option.some.injEq] at hPush
      subst hPush
      exact ⟨b' + 1, hEval⟩
    | false =>
      have stepLetBody : ∀ (v : String) (vty : Ty) (rhs body : CoreExpr) (t' : List String) (body' : CoreExpr),
          v ≠ drpName →
          exprUsesAny [drpName] (.letVal v vty rhs body) = false →
          evalExpr (b' + 1) prog2 env (.letVal v vty rhs body) = res →
          pushSingleDrop prog drpName d dty t' body = some body' →
          ∃ bOut, evalExpr bOut prog2 env (.letVal v vty rhs body') = res := by
        intro v vty rhs body t' body' hVNe hU hEv hRec
        simp only [evalExpr] at hEv
        cases hR : evalExpr b' prog2 env rhs with
        | outOfSteps => simp [hR] at hEv; exact absurd hEv.symm hNe
        | trap m =>
          simp only [hR] at hEv; subst hEv
          exact ⟨b' + 1, by simp [evalExpr, hR]⟩
        | internalError m =>
          simp only [hR] at hEv; subst hEv
          exact ⟨b' + 1, by simp [evalExpr, hR]⟩
        | ok vr =>
          simp only [hR] at hEv
          have hBodyUnused : exprUsesAny [drpName] body = false := by
            simp only [exprUsesAny, Bool.or_eq_false_iff] at hU
            have hNeB : (drpName != v) = true := by
              simp only [bne_iff_ne]; exact hVNe.symm
            simpa [List.filter_cons, hNeB] using hU.2
          rcases ih t' ((v, vr) :: env) body body' res hRec hBodyUnused hNe hEv with ⟨bB, hB⟩
          refine ⟨max b' bB + 1, ?_⟩
          simp only [evalExpr]
          have hRM : evalExpr (max b' bB) prog2 env rhs = .ok vr :=
            evalExpr_budget_monotone (Nat.le_max_left b' bB) (by simp) hR
          have hBM : evalExpr (max b' bB) prog2 ((v, vr) :: env) body' = res :=
            evalExpr_budget_monotone (Nat.le_max_right b' bB) hNe hB
          rw [hRM]; exact hBM
      cases e with
      | letVal v vty rhs body =>
        by_cases hDL : ∃ target targetTy, vty = .unit ∧ rhs = .dropVal target targetTy
        · rcases hDL with ⟨target, targetTy, rfl, rfl⟩
          unfold pushSingleDrop at hPush
          simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
          split at hPush
          · cases hPush
          · rename_i hNotEq
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNotEq
            split at hPush
            · rename_i body' hRec
              injection hPush with hEq; subst hEq
              exact stepLetBody v .unit (.dropVal target targetTy) body (tainted.filter (· != v)) body'
                hNotEq.2 hUnused hEval hRec
            · cases hPush
        · rw [pushSingleDrop_letVal_other prog drpName d dty tainted v vty rhs body hDiv hDL] at hPush
          split at hPush
          · injection hPush with hEq; subst hEq
            exact ⟨b' + 3, evalExpr_prependDrop_preserves prog2 drpName d dty (b' + 1) env _ res hUnused hNe hEval⟩
          · split at hPush
            · cases hPush
            · rename_i hNotEq
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNotEq
              split at hPush
              · cases hPush
              · cases hRec : pushSingleDrop prog drpName d dty
                  (if exprUsesAny tainted rhs && tyMayCarryBorrow prog vty then v :: tainted
                   else tainted.filter (· != v)) body with
                | some body' =>
                  dsimp only at hPush
                  rw [hRec] at hPush
                  injection hPush with hEq; subst hEq
                  exact stepLetBody v vty rhs body _ body' hNotEq.2 hUnused hEval hRec
                | none =>
                  dsimp only at hPush
                  rw [hRec] at hPush
                  cases hPush
      | caseBool s t f resTy =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨b' + 4, evalExpr_wrapLeaf_preserves prog2 drpName d dty (b' + 1) env _ res hNe hEval⟩
        · split at hPush
          · injection hPush with hEq; subst hEq
            exact ⟨b' + 3, evalExpr_prependDrop_preserves prog2 drpName d dty (b' + 1) env _ res hUnused hNe hEval⟩
          · dsimp only [bind, Option.bind] at hPush
            cases ht : pushSingleDrop prog drpName d dty tainted t with
            | none => rw [ht] at hPush; cases hPush
            | some t' =>
              rw [ht] at hPush
              cases hf : pushSingleDrop prog drpName d dty tainted f with
              | none => rw [hf] at hPush; cases hPush
              | some f' =>
                rw [hf] at hPush
                injection hPush with hEq; subst hEq
                simp only [exprUsesAny, Bool.or_eq_false_iff] at hUnused
                simp only [evalExpr] at hEval
                cases hs : evalAtom env s with
                | ok sv =>
                  cases sv with
                  | bool bv =>
                    cases bv with
                    | true =>
                      simp only [hs] at hEval
                      rcases ih tainted env t t' res ht hUnused.1.2 hNe hEval with ⟨bt, hbt⟩
                      exact ⟨bt + 1, by simp only [evalExpr, hs]; exact hbt⟩
                    | false =>
                      simp only [hs] at hEval
                      rcases ih tainted env f f' res hf hUnused.2 hNe hEval with ⟨bf, hbf⟩
                      exact ⟨bf + 1, by simp only [evalExpr, hs]; exact hbf⟩
                  | _ => exact ⟨1, by simp only [evalExpr, hs] at hEval ⊢; exact hEval⟩
                | trap _ | outOfSteps | internalError _ =>
                  exact ⟨1, by simp only [evalExpr, hs] at hEval ⊢; exact hEval⟩
      | caseInt s brs defBr resTy =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨b' + 4, evalExpr_wrapLeaf_preserves prog2 drpName d dty (b' + 1) env _ res hNe hEval⟩
        · split at hPush
          · injection hPush with hEq; subst hEq
            exact ⟨b' + 3, evalExpr_prependDrop_preserves prog2 drpName d dty (b' + 1) env _ res hUnused hNe hEval⟩
          · dsimp only [bind, Option.bind] at hPush
            cases hbrs : pushDropBranches prog drpName d dty tainted brs with
            | none => rw [hbrs] at hPush; cases hPush
            | some brs' =>
              rw [hbrs] at hPush
              cases hdef : pushSingleDrop prog drpName d dty tainted defBr with
              | none => rw [hdef] at hPush; cases hPush
              | some defBr' =>
                rw [hdef] at hPush
                injection hPush with hEq; subst hEq
                simp only [exprUsesAny, Bool.or_eq_false_iff] at hUnused
                simp only [evalExpr] at hEval
                cases hs : evalAtom env s with
                | ok sv =>
                  cases sv with
                  | int n =>
                    simp only [hs] at hEval
                    rcases findIntBranch_pushDropBranches (n := n) hbrs with ⟨hSome, hNone⟩
                    cases hf : findIntBranch n brs with
                    | some br =>
                      simp only [hf] at hEval
                      rcases hSome br hf with ⟨br', hf', hPushBr⟩
                      have hBrUnused : exprUsesAny [drpName] br = false := by
                        cases hu : exprUsesAny [drpName] br with
                        | false => rfl
                        | true =>
                          have hBrs := findIntBranch_branchesUseAny hf hu
                          rw [hUnused.1.2] at hBrs; cases hBrs
                      rcases ih tainted env br br' res hPushBr hBrUnused hNe hEval with ⟨bBr, hbBr⟩
                      exact ⟨bBr + 1, by simp only [evalExpr, hs, hf']; exact hbBr⟩
                    | none =>
                      simp only [hf] at hEval
                      have hf' := hNone hf
                      rcases ih tainted env defBr defBr' res hdef hUnused.2 hNe hEval with ⟨bD, hbD⟩
                      exact ⟨bD + 1, by simp only [evalExpr, hs, hf']; exact hbD⟩
                  | _ => exact ⟨1, by simp only [evalExpr, hs] at hEval ⊢; exact hEval⟩
                | trap _ | outOfSteps | internalError _ =>
                  exact ⟨1, by simp only [evalExpr, hs] at hEval ⊢; exact hEval⟩
      | atom a =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨b' + 4, evalExpr_wrapLeaf_preserves prog2 drpName d dty (b' + 1) env _ res hNe hEval⟩
        · injection hPush with hEq; subst hEq
          exact ⟨b' + 3, evalExpr_prependDrop_preserves prog2 drpName d dty (b' + 1) env _ res hUnused hNe hEval⟩
      | stringLit _ | unary _ _ _ | binary _ _ _ _ | callDirect _ _ _ | callForeign _ _ _
      | primCall _ _ _ | makeClosure _ _ _ | callClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _
      | makeRecord _ _ _ | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
      | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
      | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
        unfold pushSingleDrop at hPush
        simp only [hDiv, Bool.false_eq_true, ↓reduceIte] at hPush
        split at hPush
        · injection hPush with hEq; subst hEq
          exact ⟨b' + 4, evalExpr_wrapLeaf_preserves prog2 drpName d dty (b' + 1) env _ res hNe hEval⟩
        · injection hPush with hEq; subst hEq
          exact ⟨b' + 3, evalExpr_prependDrop_preserves prog2 drpName d dty (b' + 1) env _ res hUnused hNe hEval⟩

theorem evalExpr_hoistDropList_preserves (prog prog2 : CoreProgram) (drops : List (String × String × Ty))
    (rhs : CoreExpr) (b : Nat) (env : ValEnv) (res : EvalResult)
    (hNe : res ≠ .outOfSteps) (hEval : evalExpr b prog2 env rhs = res) :
    ∃ b', evalExpr b' prog2 env (hoistDropList prog rhs drops).1 = res := by
  induction drops generalizing rhs b with
  | nil => exact ⟨b, hEval⟩
  | cons tr rest ih =>
    rcases tr with ⟨drpName, d, dty⟩
    unfold hoistDropList
    dsimp only
    split
    · rename_i rhs' hMatch
      split at hMatch
      · rename_i hCanHoist
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCanHoist
        have hUnused : exprUsesAny [drpName] rhs = false :=
          exprUsesAny_left_false hCanHoist.1.2
        rcases evalExpr_pushSingleDrop_preserves prog prog2 drpName d dty b [d] env rhs rhs' res
          hMatch hUnused hNe hEval with ⟨b1, hb1⟩
        exact ih rhs' b1 hb1
      · cases hMatch
    · exact ih rhs b hEval

private theorem extractDropTail_drpNames_ne (retName : String) (retTy : Ty) (body : CoreExpr)
    (drops : List (String × String × Ty))
    (h : extractDropTail retName retTy body = some drops) :
    ∀ tr ∈ drops, tr.1 ≠ retName := by
  cases body with
  | atom a =>
    cases a with
    | var v vty =>
      unfold extractDropTail at h
      split at h
      · injection h with hEq; subst hEq; intro _ hm; cases hm
      · cases h
    | _ => simp [extractDropTail] at h
  | letVal drpName ty rhs rest =>
    cases ty with
    | unit =>
      cases rhs with
      | dropVal target dty' =>
        cases target with
        | var d dty =>
          unfold extractDropTail at h
          split at h
          · rename_i hCond
            simp only [Bool.and_eq_true, bne_iff_ne] at hCond
            cases hExt : extractDropTail retName retTy rest with
            | none => simp [hExt] at h
            | some more =>
              simp only [hExt, Option.some.injEq] at h
              subst h
              intro tr hm
              rcases List.mem_cons.mp hm with rfl | hInMore
              · exact hCond.1.2
              · exact extractDropTail_drpNames_ne retName retTy rest more hExt tr hInMore
          · cases h
        | _ => simp [extractDropTail] at h
      | _ => simp [extractDropTail] at h
    | _ => simp [extractDropTail] at h
  | _ => simp [extractDropTail] at h
termination_by sizeOf body

private theorem hoistDropList_rem_sub (prog : CoreProgram) (rhs : CoreExpr)
    (drops : List (String × String × Ty)) :
    ∀ tr ∈ (hoistDropList prog rhs drops).2, tr ∈ drops := by
  induction drops generalizing rhs with
  | nil => intro _ hm; cases hm
  | cons tr rest ih =>
    rcases tr with ⟨drpName, d, dty⟩
    unfold hoistDropList
    dsimp only
    split
    · rename_i rhs' _
      intro x hx
      exact List.Mem.tail _ (ih rhs' x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hInRest
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih rhs x hInRest)

private theorem evalExpr_extractDropTail_eq (prog2 : CoreProgram) (retName : String) (retTy : Ty)
    (body : CoreExpr) (drops : List (String × String × Ty))
    (hExt : extractDropTail retName retTy body = some drops) :
    ∀ b env v res,
      lookupVal retName env = some v →
      res ≠ .outOfSteps →
      evalExpr b prog2 env body = res →
      res = .ok v := by
  cases body with
  | atom a =>
    cases a with
    | var vn vty =>
      unfold extractDropTail at hExt
      split at hExt
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨rfl, _⟩
        intro b env v res hLk hNe hEval
        cases b with
        | zero => simp [evalExpr] at hEval; exact absurd hEval.symm hNe
        | succ b' =>
          simp only [evalExpr, evalAtom, hLk] at hEval
          exact hEval.symm
      · cases hExt
    | _ => simp [extractDropTail] at hExt
  | letVal drpName ty rhs rest =>
    cases ty with
    | unit =>
      cases rhs with
      | dropVal target dty' =>
        cases target with
        | var d dty =>
          unfold extractDropTail at hExt
          split at hExt
          · rename_i hCond
            simp only [Bool.and_eq_true, bne_iff_ne] at hCond
            cases hExtR : extractDropTail retName retTy rest with
            | none => simp [hExtR] at hExt
            | some more =>
              intro b env v res hLk hNe hEval
              cases b with
              | zero => simp [evalExpr] at hEval; exact absurd hEval.symm hNe
              | succ b' =>
                cases b' with
                | zero => simp [evalExpr] at hEval; exact absurd hEval.symm hNe
                | succ b'' =>
                  have hStep : evalExpr (b'' + 1) prog2 ((drpName, .unit) :: env) rest = res := by
                    simpa [evalExpr] using hEval
                  have hLk2 : lookupVal retName ((drpName, .unit) :: env) = some v := by
                    simp [lookupVal, beq_false_of_ne hCond.1.2, hLk]
                  exact evalExpr_extractDropTail_eq prog2 retName retTy rest more hExtR
                    (b'' + 1) ((drpName, .unit) :: env) v res hLk2 hNe hStep
          · cases hExt
        | _ => simp [extractDropTail] at hExt
      | _ => simp [extractDropTail] at hExt
    | _ => simp [extractDropTail] at hExt
  | _ => simp [extractDropTail] at hExt
termination_by sizeOf body

private theorem evalExpr_rebuildDropTail (prog2 : CoreProgram) (retName : String) (retTy : Ty)
    (drops : List (String × String × Ty)) (hNeNames : ∀ tr ∈ drops, tr.1 ≠ retName) :
    ∀ env v, lookupVal retName env = some v →
      evalExpr (drops.length + 2) prog2 env (rebuildDropTail retName retTy drops) = .ok v := by
  induction drops with
  | nil =>
    intro env v hLk
    simp [rebuildDropTail, evalExpr, evalAtom, hLk]
  | cons tr rest ih =>
    rcases tr with ⟨drpName, d, dty⟩
    intro env v hLk
    have hNeHead : drpName ≠ retName := hNeNames (drpName, d, dty) (List.Mem.head _)
    have hNeRest : ∀ x ∈ rest, x.1 ≠ retName := fun x hx => hNeNames x (List.Mem.tail _ hx)
    simp only [List.length_cons, rebuildDropTail]
    change evalExpr ((rest.length + 2) + 1) prog2 env _ = .ok v
    rw [evalExpr]
    have hDrop : evalExpr (rest.length + 2) prog2 env (.dropVal (.var d dty) dty) = .ok .unit := rfl
    rw [hDrop]
    have hLk2 : lookupVal retName ((drpName, .unit) :: env) = some v := by
      simp [lookupVal, beq_false_of_ne hNeHead, hLk]
    exact ih hNeRest ((drpName, .unit) :: env) v hLk2

/-! #### 8e. Full CompCert-Style Program-Level Semantic Preservation -/

theorem lookupFn_hoistEarlyDropsProgram (prog : CoreProgram) (name : String) :
    lookupFn name (hoistEarlyDropsProgram prog).functions =
      (lookupFn name prog.functions).map (hoistEarlyDropsFn prog) := by
  unfold hoistEarlyDropsProgram
  induction prog.functions with
  | nil => rfl
  | cons f fs ih =>
    unfold lookupFn
    have hName : (hoistEarlyDropsFn prog f).name = f.name := by
      unfold hoistEarlyDropsFn; split <;> rfl
    simp only [List.map_cons, hName]
    split
    · rfl
    · exact ih

theorem lookupClo_hoistEarlyDropsProgram (prog : CoreProgram) (name : String) :
    lookupClo name (hoistEarlyDropsProgram prog).closures =
      (lookupClo name prog.closures).map (hoistEarlyDropsClo prog) := by
  unfold hoistEarlyDropsProgram
  induction prog.closures with
  | nil => rfl
  | cons c cs ih =>
    unfold lookupClo
    have hName : (hoistEarlyDropsClo prog c).name = c.name := rfl
    simp only [List.map_cons, hName]
    split
    · rfl
    · exact ih

private theorem findIntBranch_hoistEarlyDropsBranches (prog : CoreProgram) (n : Int)
    (brs : List (Int × CoreExpr)) :
    findIntBranch n (hoistEarlyDropsBranches prog brs) =
      (findIntBranch n brs).map (hoistEarlyDropsExpr prog) := by
  induction brs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, b⟩
    simp only [hoistEarlyDropsBranches, findIntBranch]
    split
    · rfl
    · exact ih

/-- Generalized CompCert-style simulation covering both transformed user expressions (`transform = true`)
    and untouched compiler-generated function bodies (`transform = false`). -/
private theorem hoistEarlyDropsProgram_preserves_eval_aux (prog : CoreProgram) (budget : Nat) :
    ∀ (transform : Bool) (e : CoreExpr) (env : ValEnv) (res : EvalResult),
      res ≠ .outOfSteps →
      evalExpr budget prog env e = res →
      ∃ b', evalExpr b' (hoistEarlyDropsProgram prog) env
        (if transform then hoistEarlyDropsExpr prog e else e) = res := by
  induction budget with
  | zero =>
    intro _ _ _ _ hNe hEval
    simp [evalExpr] at hEval
    exact absurd hEval.symm hNe
  | succ b' ih =>
    intro transform e env res hNe hEval
    cases e with
    | atom _ | stringLit _ | unary _ _ _ | binary _ _ _ _ | callForeign _ _ _
    | makeClosure _ _ _ | makeTuple _ _ | tupleProj _ _ _ | makeRecord _ _ _
    | recordProj _ _ _ _ | recordSetInPlace _ _ _ _ _ | makeCtor _ _ _ _
    | ctorTag _ _ | ctorProj _ _ _ _ _ | makeArray _ _ | arraySet _ _ _ _ | arraySwap _ _ _ _
    | borrowVal _ _ | takeOwned _ _ | cloneVal _ _ | dropVal _ _ | freeShallow _ | trap _ _ =>
      cases transform <;>
        exact ⟨1, by simpa [hoistEarlyDropsExpr, evalExpr, hoistEarlyDropsProgram] using hEval⟩
    | callDirect fnName args retTy =>
      have hT : (if transform then hoistEarlyDropsExpr prog (.callDirect fnName args retTy)
                 else .callDirect fnName args retTy) = .callDirect fnName args retTy := by
        cases transform <;> rfl
      rw [hT]
      simp only [evalExpr] at hEval
      cases hfn : lookupFn fnName prog.functions with
      | none =>
        simp only [hfn] at hEval
        exact ⟨1, by simp [evalExpr, lookupFn_hoistEarlyDropsProgram, hfn, hEval]⟩
      | some fn =>
        simp only [hfn] at hEval
        have hP : (hoistEarlyDropsFn prog fn).params = fn.params := by
          unfold hoistEarlyDropsFn; split <;> rfl
        by_cases har : (args.length != fn.params.length) = true
        · simp only [har] at hEval
          exact ⟨1, by simp only [evalExpr, lookupFn_hoistEarlyDropsProgram, hfn, Option.map_some, hP, har]; exact hEval⟩
        · simp only [har] at hEval
          cases hat : evalAtoms env args [] with
          | error er =>
            simp only [hat] at hEval
            exact ⟨1, by simp only [evalExpr, lookupFn_hoistEarlyDropsProgram, hfn, Option.map_some, hP, har, hat]; exact hEval⟩
          | ok argVals =>
            simp only [hat] at hEval
            let callEnv := (fn.params.map Prod.fst).zip argVals
            cases hGen : fn.isCompilerGenerated with
            | true =>
              rcases ih false fn.body callEnv res hNe hEval with ⟨bBody, hBody⟩
              exact ⟨bBody + 1, by
                simp only [evalExpr, lookupFn_hoistEarlyDropsProgram, hfn, Option.map_some, har, hat,
                           hoistEarlyDropsFn, hGen, ↓reduceIte]
                simpa using hBody⟩
            | false =>
              rcases ih true fn.body callEnv res hNe hEval with ⟨bBody, hBody⟩
              exact ⟨bBody + 1, by
                simp only [evalExpr, lookupFn_hoistEarlyDropsProgram, hfn, Option.map_some, har, hat,
                           hoistEarlyDropsFn, hGen, Bool.false_eq_true, ↓reduceIte]
                simpa using hBody⟩
    | callClosure cal args retTy =>
      have hT : (if transform then hoistEarlyDropsExpr prog (.callClosure cal args retTy)
                 else .callClosure cal args retTy) = .callClosure cal args retTy := by
        cases transform <;> rfl
      rw [hT]
      simp only [evalExpr] at hEval
      cases hcal : evalAtom env cal with
      | trap _ | outOfSteps | internalError _ =>
        simp only [hcal] at hEval
        exact ⟨1, by simp only [evalExpr, hcal]; exact hEval⟩
      | ok cv =>
        simp only [hcal] at hEval
        cases cv with
        | closure cloName capVals =>
          simp only at hEval
          cases hclo : lookupClo cloName prog.closures with
          | none =>
            simp only [hclo] at hEval
            exact ⟨1, by simp only [evalExpr, hcal, lookupClo_hoistEarlyDropsProgram, hclo]; exact hEval⟩
          | some clo =>
            simp only [hclo] at hEval
            have hP : (hoistEarlyDropsClo prog clo).params = clo.params := rfl
            have hC : (hoistEarlyDropsClo prog clo).captures = clo.captures := rfl
            by_cases hcap : (capVals.length != clo.captures.length) = true
            · simp only [hcap] at hEval
              exact ⟨1, by simp only [evalExpr, hcal, lookupClo_hoistEarlyDropsProgram, hclo, Option.map_some, hC, hcap]; exact hEval⟩
            · simp only [hcap] at hEval
              by_cases har : (args.length != clo.params.length) = true
              · simp only [har] at hEval
                exact ⟨1, by simp only [evalExpr, hcal, lookupClo_hoistEarlyDropsProgram, hclo, Option.map_some, hP, hC, hcap, har]; exact hEval⟩
              · simp only [har] at hEval
                cases hat : evalAtoms env args [] with
                | error er =>
                  simp only [hat] at hEval
                  exact ⟨1, by simp only [evalExpr, hcal, lookupClo_hoistEarlyDropsProgram, hclo, Option.map_some, hP, hC, hcap, har, hat]; exact hEval⟩
                | ok argVals =>
                  simp only [hat] at hEval
                  let callEnv := (clo.params.map Prod.fst).zip argVals ++ (clo.captures.map Prod.fst).zip capVals
                  rcases ih true clo.body callEnv res hNe hEval with ⟨bBody, hBody⟩
                  exact ⟨bBody + 1, by
                    simp only [evalExpr, hcal, lookupClo_hoistEarlyDropsProgram, hclo, Option.map_some, hP, hC, hcap, har, hat]
                    simpa [hoistEarlyDropsClo] using hBody⟩
        | gcRemapFn _ _ _ =>
          exact ⟨1, by simp only [evalExpr, hcal]; exact hEval⟩
        | _ =>
          exact ⟨1, by simp only [evalExpr, hcal]; exact hEval⟩
    | primCall op args retTy =>
      have hT : (if transform then hoistEarlyDropsExpr prog (.primCall op args retTy)
                 else .primCall op args retTy) = .primCall op args retTy := by
        cases transform <;> rfl
      rw [hT]
      simp only [evalExpr] at hEval
      cases hat : evalAtoms env args [] with
      | error er =>
        simp only [hat] at hEval
        exact ⟨1, by simp only [evalExpr, hat]; exact hEval⟩
      | ok argVals =>
        simp only [hat] at hEval
        have hCloSim : ∀ cloVal cArgs res', res' ≠ .outOfSteps ->
            evalCloStep prog (evalExpr b' prog) cloVal cArgs = res' ->
            ∃ bOut, evalCloStep (hoistEarlyDropsProgram prog) (evalExpr bOut (hoistEarlyDropsProgram prog)) cloVal cArgs = res' := by
          intro cloVal cArgs res' hNe' hStep
          unfold evalCloStep at hStep ⊢
          cases cloVal with
          | closure cloName capVals =>
            simp only at hStep ⊢
            cases hclo : lookupClo cloName prog.closures with
            | none =>
              simp only [hclo] at hStep
              exact ⟨0, by simp only [lookupClo_hoistEarlyDropsProgram, hclo]; exact hStep⟩
            | some clo =>
              simp only [hclo] at hStep
              have hP : (hoistEarlyDropsClo prog clo).params = clo.params := rfl
              have hC : (hoistEarlyDropsClo prog clo).captures = clo.captures := rfl
              by_cases hAr : (capVals.length != clo.captures.length || cArgs.length != clo.params.length) = true
              · simp only [hAr, ↓reduceIte] at hStep
                exact ⟨0, by simp only [lookupClo_hoistEarlyDropsProgram, hclo, Option.map_some, hP, hC, hAr, ↓reduceIte]; exact hStep⟩
              · simp only [hAr, Bool.false_eq_true, ↓reduceIte] at hStep
                let callEnv := (clo.params.map Prod.fst).zip cArgs ++ (clo.captures.map Prod.fst).zip capVals
                rcases ih true clo.body callEnv res' hNe' hStep with ⟨bBody, hBody⟩
                exact ⟨bBody, by
                  simp only [lookupClo_hoistEarlyDropsProgram, hclo, Option.map_some, hP, hC, hAr, Bool.false_eq_true, ↓reduceIte]
                  simpa [hoistEarlyDropsClo] using hBody⟩
          | gcRemapFn _ _ _ => exact ⟨0, hStep⟩
          | _ => exact ⟨0, hStep⟩
        rcases evalPrimCall_sim prog (hoistEarlyDropsProgram prog) b' hCloSim op argVals retTy hNe hEval with ⟨bOut, hbOut⟩
        exact ⟨bOut + 1, by simp only [evalExpr, hat]; exact hbOut⟩
    | caseBool s t f resTy =>
      simp only [evalExpr] at hEval
      cases hs : evalAtom env s with
      | ok sv =>
        cases sv with
        | bool bv =>
          cases bv with
          | true =>
            simp only [hs] at hEval
            rcases ih transform t env res hNe hEval with ⟨bt, hbt⟩
            cases transform <;> exact ⟨bt + 1, by simpa [hoistEarlyDropsExpr, evalExpr, hs] using hbt⟩
          | false =>
            simp only [hs] at hEval
            rcases ih transform f env res hNe hEval with ⟨bf, hbf⟩
            cases transform <;> exact ⟨bf + 1, by simpa [hoistEarlyDropsExpr, evalExpr, hs] using hbf⟩
        | _ =>
          simp only [hs] at hEval
          cases transform <;> exact ⟨1, by simp only [↓reduceIte, Bool.false_eq_true, hoistEarlyDropsExpr, evalExpr, hs]; exact hEval⟩
      | trap _ | outOfSteps | internalError _ =>
        simp only [hs] at hEval
        cases transform <;> exact ⟨1, by simp only [↓reduceIte, Bool.false_eq_true, hoistEarlyDropsExpr, evalExpr, hs]; exact hEval⟩
    | caseInt s brs defBr resTy =>
      simp only [evalExpr] at hEval
      cases hs : evalAtom env s with
      | ok sv =>
        cases sv with
        | int n =>
          simp only [hs] at hEval
          cases hf : findIntBranch n brs with
          | some br =>
            simp only [hf] at hEval
            rcases ih transform br env res hNe hEval with ⟨bBr, hbBr⟩
            cases transform with
            | false =>
              exact ⟨bBr + 1, by simpa [evalExpr, hs, hf] using hbBr⟩
            | true =>
              exact ⟨bBr + 1, by
                simpa [hoistEarlyDropsExpr, evalExpr, hs, findIntBranch_hoistEarlyDropsBranches, hf] using hbBr⟩
          | none =>
            simp only [hf] at hEval
            rcases ih transform defBr env res hNe hEval with ⟨bD, hbD⟩
            cases transform with
            | false =>
              exact ⟨bD + 1, by simpa [evalExpr, hs, hf] using hbD⟩
            | true =>
              exact ⟨bD + 1, by
                simpa [hoistEarlyDropsExpr, evalExpr, hs, findIntBranch_hoistEarlyDropsBranches, hf] using hbD⟩
        | _ =>
          simp only [hs] at hEval
          cases transform <;> exact ⟨1, by simp only [↓reduceIte, Bool.false_eq_true, hoistEarlyDropsExpr, evalExpr, hs]; exact hEval⟩
      | trap _ | outOfSteps | internalError _ =>
        simp only [hs] at hEval
        cases transform <;> exact ⟨1, by simp only [↓reduceIte, Bool.false_eq_true, hoistEarlyDropsExpr, evalExpr, hs]; exact hEval⟩
    | letVal name ty rhs body =>
      simp only [evalExpr] at hEval
      cases transform with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hR : evalExpr b' prog env rhs with
        | outOfSteps => simp [hR] at hEval; exact absurd hEval.symm hNe
        | trap m =>
          simp only [hR] at hEval; subst hEval
          rcases ih false rhs env (.trap m) (by simp) hR with ⟨bR', hR'⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hR'
          exact ⟨bR' + 1, by simp [evalExpr, hR']⟩
        | internalError m =>
          simp only [hR] at hEval; subst hEval
          rcases ih false rhs env (.internalError m) (by simp) hR with ⟨bR', hR'⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hR'
          exact ⟨bR' + 1, by simp [evalExpr, hR']⟩
        | ok vr =>
          simp only [hR] at hEval
          rcases ih false rhs env (.ok vr) (by simp) hR with ⟨bR', hR'⟩
          rcases ih false body ((name, vr) :: env) res hNe hEval with ⟨bB', hB'⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hR' hB'
          refine ⟨max bR' bB' + 1, ?_⟩
          simp only [evalExpr]
          rw [evalExpr_budget_monotone (Nat.le_max_left bR' bB') (by simp) hR']
          exact evalExpr_budget_monotone (Nat.le_max_right bR' bB') hNe hB'
      | true =>
        simp only [↓reduceIte]
        cases hR : evalExpr b' prog env rhs with
        | outOfSteps => simp [hR] at hEval; exact absurd hEval.symm hNe
        | trap m =>
          simp only [hR] at hEval; subst hEval
          rcases ih true rhs env (.trap m) (by simp) hR with ⟨bR', hR'⟩
          simp only [↓reduceIte] at hR'
          simp only [hoistEarlyDropsExpr]
          cases hExt : extractDropTail name ty (hoistEarlyDropsExpr prog body) with
          | none => exact ⟨bR' + 1, by simp [evalExpr, hR']⟩
          | some drops =>
            dsimp only
            split
            · exact ⟨bR' + 1, by simp [evalExpr, hR']⟩
            · rcases evalExpr_hoistDropList_preserves prog (hoistEarlyDropsProgram prog) drops
                (hoistEarlyDropsExpr prog rhs) bR' env (.trap m) (by simp) hR' with ⟨bH, hH⟩
              split
              · exact ⟨bH, hH⟩
              · exact ⟨bH + 1, by simp [evalExpr, hH]⟩
        | internalError m =>
          simp only [hR] at hEval; subst hEval
          rcases ih true rhs env (.internalError m) (by simp) hR with ⟨bR', hR'⟩
          simp only [↓reduceIte] at hR'
          simp only [hoistEarlyDropsExpr]
          cases hExt : extractDropTail name ty (hoistEarlyDropsExpr prog body) with
          | none => exact ⟨bR' + 1, by simp [evalExpr, hR']⟩
          | some drops =>
            dsimp only
            split
            · exact ⟨bR' + 1, by simp [evalExpr, hR']⟩
            · rcases evalExpr_hoistDropList_preserves prog (hoistEarlyDropsProgram prog) drops
                (hoistEarlyDropsExpr prog rhs) bR' env (.internalError m) (by simp) hR' with ⟨bH, hH⟩
              split
              · exact ⟨bH, hH⟩
              · exact ⟨bH + 1, by simp [evalExpr, hH]⟩
        | ok vr =>
          simp only [hR] at hEval
          rcases ih true rhs env (.ok vr) (by simp) hR with ⟨bR', hR'⟩
          rcases ih true body ((name, vr) :: env) res hNe hEval with ⟨bB', hB'⟩
          simp only [↓reduceIte] at hR' hB'
          simp only [hoistEarlyDropsExpr]
          cases hExt : extractDropTail name ty (hoistEarlyDropsExpr prog body) with
          | none =>
            refine ⟨max bR' bB' + 1, ?_⟩
            simp only [evalExpr]
            rw [evalExpr_budget_monotone (Nat.le_max_left bR' bB') (by simp) hR']
            exact evalExpr_budget_monotone (Nat.le_max_right bR' bB') hNe hB'
          | some drops =>
            have hResEq : res = .ok vr :=
              evalExpr_extractDropTail_eq (hoistEarlyDropsProgram prog) name ty
                (hoistEarlyDropsExpr prog body) drops hExt bB' ((name, vr) :: env) vr res
                (by simp [lookupVal]) hNe hB'
            subst hResEq
            dsimp only
            split
            · refine ⟨max bR' bB' + 1, ?_⟩
              simp only [evalExpr]
              rw [evalExpr_budget_monotone (Nat.le_max_left bR' bB') (by simp) hR']
              exact evalExpr_budget_monotone (Nat.le_max_right bR' bB') (by simp) hB'
            · rcases evalExpr_hoistDropList_preserves prog (hoistEarlyDropsProgram prog) drops
                (hoistEarlyDropsExpr prog rhs) bR' env (.ok vr) (by simp) hR' with ⟨bH, hH⟩
              split
              · exact ⟨bH, hH⟩
              · have hNeAll := extractDropTail_drpNames_ne name ty _ drops hExt
                have hNeRem : ∀ tr ∈ (hoistDropList prog (hoistEarlyDropsExpr prog rhs) drops).2, tr.1 ≠ name :=
                  fun tr htr => hNeAll tr (hoistDropList_rem_sub prog _ drops tr htr)
                let remDrops := (hoistDropList prog (hoistEarlyDropsExpr prog rhs) drops).2
                have hTail := evalExpr_rebuildDropTail (hoistEarlyDropsProgram prog) name ty remDrops hNeRem
                  ((name, vr) :: env) vr (by simp [lookupVal])
                refine ⟨max bH (remDrops.length + 2) + 1, ?_⟩
                simp only [evalExpr]
                rw [evalExpr_budget_monotone (Nat.le_max_left bH _) (by simp) hH]
                exact evalExpr_budget_monotone (Nat.le_max_right bH _) (by simp) hTail

/-- **Unconditional CompCert-Style Operational Semantic Preservation for `hoistEarlyDropsProgram`:**
    For ANY `CoreProgram`, evaluating `hoistEarlyDropsExpr prog e` inside `hoistEarlyDropsProgram prog`
    produces the exact same `EvalResult` as evaluating `e` inside `prog`. -/
theorem hoistEarlyDropsProgram_preserves_eval (prog : CoreProgram) (budget : Nat)
    (e : CoreExpr) (env : ValEnv) (res : EvalResult)
    (hNe : res ≠ .outOfSteps) (hEval : evalExpr budget prog env e = res) :
    ∃ b', evalExpr b' (hoistEarlyDropsProgram prog) env (hoistEarlyDropsExpr prog e) = res :=
  hoistEarlyDropsProgram_preserves_eval_aux prog budget true e env res hNe hEval

/-- **Unconditional End-to-End `evalMain` Preservation for `hoistEarlyDropsProgram`:** -/
theorem hoistEarlyDropsProgram_preserves_evalMain (prog : CoreProgram)
    (budget : Nat) (res : EvalResult) (hNe : res ≠ .outOfSteps)
    (hMain : evalMain prog budget = res) :
    ∃ b', evalMain (hoistEarlyDropsProgram prog) b' = res := by
  unfold evalMain at hMain ⊢
  rw [lookupFn_hoistEarlyDropsProgram]
  cases hFind : lookupFn "main" prog.functions with
  | none =>
    rw [hFind] at hMain
    exact ⟨budget, hMain⟩
  | some mainFn =>
    rw [hFind] at hMain
    simp only [Option.map_some]
    have hParams : (hoistEarlyDropsFn prog mainFn).params = mainFn.params := by
      unfold hoistEarlyDropsFn; split <;> rfl
    rw [hParams]
    by_cases hEmpty : (!mainFn.params.isEmpty) = true
    · simp only [hEmpty] at hMain ⊢
      exact ⟨budget, hMain⟩
    · simp only [hEmpty] at hMain ⊢
      cases hGen : mainFn.isCompilerGenerated with
      | true =>
        rcases hoistEarlyDropsProgram_preserves_eval_aux prog budget false mainFn.body [] res hNe hMain with ⟨b', hb'⟩
        exact ⟨b', by simpa [hoistEarlyDropsFn, hGen] using hb'⟩
      | false =>
        rcases hoistEarlyDropsProgram_preserves_eval_aux prog budget true mainFn.body [] res hNe hMain with ⟨b', hb'⟩
        exact ⟨b', by simpa [hoistEarlyDropsFn, hGen] using hb'⟩

/-- **End-to-End Composed Drop Pipeline Theorem (`compileModulesToCore` Stage 5):**
    Directly connects `insertProgramDropsChecked rawProg = .ok p` followed by
    `hoistEarlyDropsProgram p` (exact compiler sequence in `Xylem/Core/Compile.lean`)
    to exact operational preservation under `Eval.evalMain`. -/
theorem compileDrops_preserves_evalMain (rawProg p : CoreProgram)
    (hProg : ProgramNoReservedNames rawProg)
    (hOk : insertProgramDropsChecked rawProg = .ok p)
    (budget : Nat) (res : EvalResult) (hNe : res ≠ .outOfSteps)
    (hMain : evalMain rawProg budget = res) :
    ∃ b', evalMain (hoistEarlyDropsProgram p) b' = res := by
  rcases insertProgramDropsChecked_preserves_evalMain rawProg p hProg hOk budget res hNe hMain with ⟨b1, hb1⟩
  exact hoistEarlyDropsProgram_preserves_evalMain p b1 res hNe hb1

/-! #### 8f. Discriminating Positive & Negative Witness Theorems -/

/-- **Positive Witness (Tail-Call Restoration & Early Drop):**
    Proves that on a recursive loop borrowing a fresh local `String` before tail-recursing,
    `insertFnDrops` wraps the tail call in `_ret_0` (breaking TCO and retaining heap), while
    `hoistEarlyDropsFn` eliminates `_ret_0`, places `dropVal s` strictly *before* `callDirect "loop"`,
    and restores `callDirect "loop"` directly to tail position. -/
theorem hoistEarlyDrops_restores_tail_call_witness :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "TcoWitness", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let loopFn : CoreFn :=
      { name := "loop", params := [("n", .int)], retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "iter")
            (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
              (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
                (.callDirect "loop" [.var "k" .int] .int))) }
    let afterInsert := insertFnDrops prog loopFn
    let afterHoist := hoistEarlyDropsFn prog afterInsert
    afterInsert.body =
      .letVal "s" .string (.stringLit "iter")
        (.letVal "_ret_0" .int
          (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
            (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
              (.callDirect "loop" [.var "k" .int] .int)))
          (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
            (.atom (.var "_ret_0" .int)))) ∧
    afterHoist.body =
      .letVal "s" .string (.stringLit "iter")
        (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
          (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
            (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
              (.callDirect "loop" [.var "k" .int] .int)))) := by
  intro prog loopFn afterInsert afterHoist
  have hIns : afterInsert =
      { name := "loop", params := [("n", .int)], retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "iter")
            (.letVal "_ret_0" .int
              (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
                (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
                  (.callDirect "loop" [.var "k" .int] .int)))
              (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
                (.atom (.var "_ret_0" .int)))) } := rfl
  constructor
  · rw [hIns]
  · change (hoistEarlyDropsFn prog afterInsert).body = _
    rw [hIns]
    let inner : CoreExpr :=
      .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
        (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
          (.callDirect "loop" [.var "k" .int] .int))
    let expectedInner : CoreExpr :=
      .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
        (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
          (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
            (.callDirect "loop" [.var "k" .int] .int)))
    have hCB1 : tyMayCarryBorrow prog (.borrow .string) = true := rfl
    have hCB2 : tyMayCarryBorrow prog .int = false := rfl
    have hCh1 : tyMayContainChannelOrFn prog (.borrow .string) = false := rfl
    have hInner : hoistEarlyDropsExpr prog inner = inner := by
      simp [inner, hoistEarlyDropsExpr, extractDropTail]
    have hTail : hoistEarlyDropsExpr prog
        (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int))) =
        .letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int)) := by
      simp [hoistEarlyDropsExpr, extractDropTail]
    have hCan : canDropEarly prog "s" ["s"] inner = true := by
      simp [inner, canDropEarly, exprDiverges, exprUsesAny, atomUsesAny, exprHasBorrowSink,
            Atom.ty, hCB1, hCB2, hCh1]
    have hPush : pushSingleDrop prog "_drp_1" "s" .string ["s"] inner = some expectedInner := by
      simp [inner, expectedInner, pushSingleDrop, exprDiverges, exprUsesAny, atomUsesAny,
            exprHasBorrowSink, Atom.ty, hCB1, hCB2, hCh1]
    have hLr : s!"{"_drp_1"}_r" = "_drp_1_r" := rfl
    have hTy : inner.ty = .int := rfl
    have hList : hoistDropList prog inner [("_drp_1", "s", .string)] = (expectedInner, []) := by
      simp [hoistDropList, inner, hCan, hPush, hLr, exprUsesAny, atomUsesAny]
    change hoistEarlyDropsExpr prog
        (.letVal "s" .string (.stringLit "iter")
          (.letVal "_ret_0" .int inner
            (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int))))) =
      .letVal "s" .string (.stringLit "iter") expectedInner
    rw [hoistEarlyDropsExpr]
    dsimp only
    have hMid : hoistEarlyDropsExpr prog
        (.letVal "_ret_0" .int inner
          (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int)))) =
        expectedInner := by
      rw [hoistEarlyDropsExpr]
      simp [hInner, hTail, extractDropTail, isDrpPrefix, hList, hTy, bne, BEq.beq, Ty.beq]
    rw [hMid]
    simp [hoistEarlyDropsExpr, extractDropTail, expectedInner]

/-- **Negative Safety Witness 1 (Live Borrow Across Call — Zero UAF):**
    When a call directly consumes a borrow `&s`, `hoistEarlyDropsFn` MUST keep `dropVal s`
    strictly *after* the call (never freeing `s` while `&s` is live). -/
theorem hoistEarlyDrops_preserves_live_borrow_across_call_witness :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "LiveBorrowWitness", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let fn : CoreFn :=
      { name := "useAfter", params := [], retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "alive")
            (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
              (.callDirect "useRef" [.var "r" (.borrow .string)] .int)) }
    let afterInsert := insertFnDrops prog fn
    let afterHoist := hoistEarlyDropsFn prog afterInsert
    afterHoist.body = afterInsert.body := by
  intro prog fn afterInsert afterHoist
  have hIns : afterInsert =
      { name := "useAfter", params := [], retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "alive")
            (.letVal "_ret_0" .int
              (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
                (.callDirect "useRef" [.var "r" (.borrow .string)] .int))
              (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
                (.atom (.var "_ret_0" .int)))) } := rfl
  change (hoistEarlyDropsFn prog afterInsert).body = afterInsert.body
  rw [hIns]
  simp [hoistEarlyDropsFn, hoistEarlyDropsExpr, extractDropTail, isDrpPrefix, hoistDropList,
        exprUsesAny, atomUsesAny, canDropEarly, exprDiverges, exprHasBorrowSink,
        tyMayCarryBorrow, tyMayCarryBorrow.go, rebuildDropTail, CoreExpr.ty, BEq.beq, Ty.beq]

/-- **Negative Safety Witness 2 (Diverging Trap Branch — Zero Double-Free):**
    When a diverging `caseBool` branch moves `s` into `consume(s)` and then executes `.trap`,
    while the sibling branch borrows `s` and tail-recurses, `hoistEarlyDropsFn` hoists `dropVal s`
    before the tail call in the non-diverging branch and leaves the diverging branch untouched
    (never inserting a second `dropVal s` after `consume(s)`). -/
theorem hoistEarlyDrops_skips_diverging_trap_branch_witness :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "TrapBranchWitness", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let fn : CoreFn :=
      { name := "branchLoop", params := [("cond", .bool)], retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "once")
            (.caseBool (.var "cond" .bool)
              (.letVal "_u" .unit (.callDirect "consume" [.var "s" .string] .unit)
                (.letVal "_y" .int (.callDirect "other" [] .int)
                  (.trap .divByZero .int)))
              (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
                (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
                  (.callDirect "branchLoop" [.boolLit false] .int)))
              .int) }
    let afterHoist := hoistEarlyDropsFn prog (insertFnDrops prog fn)
    afterHoist.body =
      .letVal "s" .string (.stringLit "once")
        (.caseBool (.var "cond" .bool)
          (.letVal "_u" .unit (.callDirect "consume" [.var "s" .string] .unit)
            (.letVal "_y" .int (.callDirect "other" [] .int)
              (.trap .divByZero .int)))
          (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
            (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
              (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
                (.callDirect "branchLoop" [.boolLit false] .int))))
          .int) := by
  intro prog fn afterHoist
  let brT : CoreExpr :=
    .letVal "_u" .unit (.callDirect "consume" [.var "s" .string] .unit)
      (.letVal "_y" .int (.callDirect "other" [] .int) (.trap .divByZero .int))
  let brF : CoreExpr :=
    .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
      (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
        (.callDirect "branchLoop" [.boolLit false] .int))
  let brFExpected : CoreExpr :=
    .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
      (.letVal "k" .int (.callDirect "len" [.var "r" (.borrow .string)] .int)
        (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
          (.callDirect "branchLoop" [.boolLit false] .int)))
  let inner : CoreExpr := .caseBool (.var "cond" .bool) brT brF .int
  let expectedInner : CoreExpr := .caseBool (.var "cond" .bool) brT brFExpected .int
  have hIns : insertFnDrops prog fn =
      { name := "branchLoop", params := [("cond", .bool)], retTy := .int
      , body := .letVal "s" .string (.stringLit "once")
          (.letVal "_ret_0" .int inner
            (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string)
              (.atom (.var "_ret_0" .int)))) } := rfl
  have hCB1 : tyMayCarryBorrow prog (.borrow .string) = true := rfl
  have hCB2 : tyMayCarryBorrow prog .int = false := rfl
  have hCh1 : tyMayContainChannelOrFn prog (.borrow .string) = false := rfl
  have hInner : hoistEarlyDropsExpr prog inner = inner := by
    simp [inner, brT, brF, hoistEarlyDropsExpr, extractDropTail]
  have hTail : hoistEarlyDropsExpr prog
      (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int))) =
      .letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int)) := by
    simp [hoistEarlyDropsExpr, extractDropTail]
  have hDivT : exprDiverges brT = true := by simp [brT, exprDiverges]
  have hDivF : exprDiverges brF = false := by simp [brF, exprDiverges]
  have hCan : canDropEarly prog "s" ["s"] inner = true := by
    simp [inner, brT, brF, canDropEarly, exprDiverges, exprUsesAny, atomUsesAny,
          exprHasBorrowSink, Atom.ty, hCB1, hCB2, hCh1]
  have hPushT : pushSingleDrop prog "_drp_1" "s" .string ["s"] brT = some brT := by
    unfold pushSingleDrop
    rw [hDivT]; rfl
  have hPushF : pushSingleDrop prog "_drp_1" "s" .string ["s"] brF = some brFExpected := by
    simp [brF, brFExpected, pushSingleDrop, exprDiverges, exprUsesAny, atomUsesAny,
          exprHasBorrowSink, Atom.ty, hCB1, hCB2, hCh1]
  have hUseT : exprUsesAny ["s"] brT = true := by
    simp [brT, exprUsesAny, atomUsesAny]
  have hPush : pushSingleDrop prog "_drp_1" "s" .string ["s"] inner = some expectedInner := by
    rw [pushSingleDrop]
    simp [expectedInner, exprDiverges, hDivT, hDivF, hUseT, atomUsesAny,
          bind, Option.bind, hPushT, hPushF]
  have hLr : s!"{"_drp_1"}_r" = "_drp_1_r" := rfl
  have hTy : inner.ty = .int := rfl
  have hList : hoistDropList prog inner [("_drp_1", "s", .string)] = (expectedInner, []) := by
    simp [hoistDropList, inner, brT, brF, hCan, hPush, hLr, exprUsesAny, atomUsesAny]
  change (hoistEarlyDropsFn prog (insertFnDrops prog fn)).body =
    .letVal "s" .string (.stringLit "once") expectedInner
  rw [hIns]
  change hoistEarlyDropsExpr prog
      (.letVal "s" .string (.stringLit "once")
        (.letVal "_ret_0" .int inner
          (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int))))) =
    .letVal "s" .string (.stringLit "once") expectedInner
  rw [hoistEarlyDropsExpr]
  dsimp only
  have hMid : hoistEarlyDropsExpr prog
      (.letVal "_ret_0" .int inner
        (.letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int)))) =
      expectedInner := by
    rw [hoistEarlyDropsExpr]
    simp [hInner, hTail, extractDropTail, isDrpPrefix, hList, hTy, bne, BEq.beq, Ty.beq]
  rw [hMid]
  simp [hoistEarlyDropsExpr, extractDropTail, expectedInner]

/-- **Negative Safety Witness 3 (Invariant Channel Borrow Sink — Zero UAF):**
    When a borrow `&s` is sent into a `Reply (&String)` channel handle via a call returning `.unit`,
    `hoistEarlyDropsFn` MUST NOT hoist `dropVal s` past the send call (preventing UAF when the
    paired `Awaiter (&String)` later receives `&s`). -/
theorem hoistEarlyDrops_blocks_channel_borrow_sink_witness :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "ChanSinkWitness", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let fn : CoreFn :=
      { name := "sendAndRecv"
      , params := [("rep", .reply (.borrow .string)), ("aw", .awaiter (.borrow .string))]
      , retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "chan")
            (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
              (.letVal "_u" .unit (.callDirect "Oneshot.send" [.var "rep" (.reply (.borrow .string)), .var "r" (.borrow .string)] .unit)
                (.callDirect "useAwaiter" [.var "aw" (.awaiter (.borrow .string))] .int))) }
    let afterInsert := insertFnDrops prog fn
    let afterHoist := hoistEarlyDropsFn prog afterInsert
    afterHoist.body = afterInsert.body := by
  intro prog fn afterInsert afterHoist
  let inner : CoreExpr :=
    .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
      (.letVal "_u" .unit (.callDirect "Oneshot.send" [.var "rep" (.reply (.borrow .string)), .var "r" (.borrow .string)] .unit)
        (.callDirect "useAwaiter" [.var "aw" (.awaiter (.borrow .string))] .int))
  let tail : CoreExpr :=
    .letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int))
  have hIns : afterInsert =
      { name := "sendAndRecv"
      , params := [("rep", .reply (.borrow .string)), ("aw", .awaiter (.borrow .string))]
      , retTy := .int
      , body := .letVal "s" .string (.stringLit "chan") (.letVal "_ret_0" .int inner tail) } := rfl
  have hCB : tyMayCarryBorrow prog (.borrow .string) = true := rfl
  have hSink : tyMayContainChannelOrFn prog (.reply (.borrow .string)) = true := rfl
  have hInner : hoistEarlyDropsExpr prog inner = inner := by
    simp [inner, hoistEarlyDropsExpr, extractDropTail]
  have hTail : hoistEarlyDropsExpr prog tail = tail := by
    simp [tail, hoistEarlyDropsExpr, extractDropTail]
  have hCan : canDropEarly prog "s" ["s"] inner = false := by
    simp [inner, canDropEarly, exprDiverges, exprUsesAny, atomUsesAny, exprHasBorrowSink, Atom.ty, hCB, hSink]
  have hList : hoistDropList prog inner [("_drp_1", "s", .string)] = (inner, [("_drp_1", "s", .string)]) := by
    simp [hoistDropList, inner, hCan, exprUsesAny, atomUsesAny]
  change (hoistEarlyDropsFn prog afterInsert).body = afterInsert.body
  rw [hIns]
  change hoistEarlyDropsExpr prog (.letVal "s" .string (.stringLit "chan") (.letVal "_ret_0" .int inner tail)) =
    .letVal "s" .string (.stringLit "chan") (.letVal "_ret_0" .int inner tail)
  rw [hoistEarlyDropsExpr]
  dsimp only
  have hMid : hoistEarlyDropsExpr prog (.letVal "_ret_0" .int inner tail) = .letVal "_ret_0" .int inner tail := by
    rw [hoistEarlyDropsExpr]
    simp [hInner, hTail, extractDropTail, isDrpPrefix, hList, rebuildDropTail, BEq.beq, Ty.beq, tail]
  rw [hMid]
  simp [hoistEarlyDropsExpr, extractDropTail]

/-- **Negative Safety Witness 4 (Built-in `.binary .oneshotSend` Borrow Sink — Zero UAF):**
    `Oneshot.send` lowers to `.binary .oneshotSend` (not `.callDirect`), so `exprHasBorrowSink`
    MUST also block hoisting `dropVal s` past `.binary .oneshotSend rep (&s)` — directly witnessing
    the fix for the ASan-detected invariant-channel UAF. -/
theorem hoistEarlyDrops_blocks_binary_oneshot_send_witness :
    let prog : CoreProgram :=
      { layer := .core, moduleName := "BinOneshotWitness", exports := []
      , adts := [], records := [], foreigns := [], functions := [], closures := [] }
    let fn : CoreFn :=
      { name := "sendAndRecvBin"
      , params := [("rep", .reply (.borrow .string)), ("aw", .awaiter (.borrow .string))]
      , retTy := .int
      , body :=
          .letVal "s" .string (.stringLit "chan")
            (.letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
              (.letVal "_u" .unit (.binary .oneshotSend (.var "rep" (.reply (.borrow .string))) (.var "r" (.borrow .string)) .unit)
                (.letVal "got" (.borrow .string) (.unary .oneshotRecv (.var "aw" (.awaiter (.borrow .string))) (.borrow .string))
                  (.unary .stringLength (.var "got" (.borrow .string)) .int)))) }
    let afterInsert := insertFnDrops prog fn
    let afterHoist := hoistEarlyDropsFn prog afterInsert
    afterHoist.body = afterInsert.body := by
  intro prog fn afterInsert afterHoist
  let inner : CoreExpr :=
    .letVal "r" (.borrow .string) (.borrowVal (.var "s" .string) (.borrow .string))
      (.letVal "_u" .unit (.binary .oneshotSend (.var "rep" (.reply (.borrow .string))) (.var "r" (.borrow .string)) .unit)
        (.letVal "got" (.borrow .string) (.unary .oneshotRecv (.var "aw" (.awaiter (.borrow .string))) (.borrow .string))
          (.unary .stringLength (.var "got" (.borrow .string)) .int)))
  let tail : CoreExpr :=
    .letVal "_drp_1" .unit (.dropVal (.var "s" .string) .string) (.atom (.var "_ret_0" .int))
  have hIns : afterInsert =
      { name := "sendAndRecvBin"
      , params := [("rep", .reply (.borrow .string)), ("aw", .awaiter (.borrow .string))]
      , retTy := .int
      , body := .letVal "s" .string (.stringLit "chan") (.letVal "_ret_0" .int inner tail) } := rfl
  have hCB : tyMayCarryBorrow prog (.borrow .string) = true := rfl
  have hInner : hoistEarlyDropsExpr prog inner = inner := by
    simp [inner, hoistEarlyDropsExpr, extractDropTail]
  have hTail : hoistEarlyDropsExpr prog tail = tail := by
    simp [tail, hoistEarlyDropsExpr, extractDropTail]
  have hOp : (CoreBinOp.oneshotSend == CoreBinOp.oneshotSend) = true := rfl
  have hCan : canDropEarly prog "s" ["s"] inner = false := by
    simp [inner, canDropEarly, exprDiverges, exprUsesAny, atomUsesAny, exprHasBorrowSink, hCB, hOp]
  have hList : hoistDropList prog inner [("_drp_1", "s", .string)] = (inner, [("_drp_1", "s", .string)]) := by
    simp [hoistDropList, inner, hCan, exprUsesAny, atomUsesAny]
  change (hoistEarlyDropsFn prog afterInsert).body = afterInsert.body
  rw [hIns]
  change hoistEarlyDropsExpr prog (.letVal "s" .string (.stringLit "chan") (.letVal "_ret_0" .int inner tail)) =
    .letVal "s" .string (.stringLit "chan") (.letVal "_ret_0" .int inner tail)
  rw [hoistEarlyDropsExpr]
  dsimp only
  have hMid : hoistEarlyDropsExpr prog (.letVal "_ret_0" .int inner tail) = .letVal "_ret_0" .int inner tail := by
    rw [hoistEarlyDropsExpr]
    simp [hInner, hTail, extractDropTail, isDrpPrefix, hList, rebuildDropTail, BEq.beq, Ty.beq, tail]
  rw [hMid]
  simp [hoistEarlyDropsExpr, extractDropTail]

end Xylem.Core
