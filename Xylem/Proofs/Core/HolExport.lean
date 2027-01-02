import Xylem.Core.HolExport
import Xylem.Core.Eval

namespace Xylem.Proofs.Core.HolExport

open Xylem.Core

/-!
Extrinsic Lean 4 verification theorems for Layer 1 (`Xylem.Core.HolExport`).
Proves fail-closed translation & VC-generation invariants, closedness of exported
`HolFnDef`s and `ProofObligation`s, first-class trap/precondition/decreases rejection,
binder shadowing, `HolTerm.inByte` well-typedness, and semantic soundness of
`BuiltinOp.canTrap` against `Eval.evalUnary` / `Eval.evalBinary`.
Zero `sorry`, zero `admit`, zero custom axioms.
-/

/-! ### Nominal identity across verified interfaces -/

private theorem decode_prefix (cs member acc : List Char) (h : '$' ∉ cs) :
    holNameChars ((cs.foldr (fun c tail =>
        if c == '_' then '_' :: '_' :: tail
        else if c == '.' then '_' :: 'd' :: tail
        else c :: tail) []) ++ '$' :: member) acc = acc.reverse ++ cs ++ '.' :: member := by
  induction cs generalizing acc with
  | nil => simp [holNameChars]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldr_cons]
    simp only [beq_iff_eq] at ih
    by_cases hu : c = '_'
    · subst c; simp [holNameChars, ih _ h.2]
    by_cases hd : c = '.'
    · subst c; simp [holNameChars, ih _ h.2]
    have h₁ : c ≠ '$' := Ne.symm h.1
    simp [hu, hd, holNameChars, ih _ h.2]

/-- The production HOL representation of a user type has its defining module,
    even for nested module paths and names containing underscores. -/
theorem holQualifiedName_qualify (m n : String) (h : '$' ∉ m.toList) :
    holQualifiedName (qualifyName m false n) = m ++ "." ++ n := by
  change holQualifiedName (escapeModName m ++ "$" ++ n) = _
  apply String.toList_injective
  simp only [holQualifiedName, String.toList_ofList, String.toList_append, List.append_assoc, escapeModName]
  exact decode_prefix m.toList n.toList [] h

private theorem split_member (xs ys as bs : List Char) (hx : '.' ∉ xs) (hy : '.' ∉ ys)
    (eq : xs ++ '.' :: as = ys ++ '.' :: bs) : xs = ys ∧ as = bs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => injection eq with heq _; exact absurd (heq.symm ▸ List.Mem.head _) hx
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at eq
      simp only [List.mem_cons, not_or] at hx hy
      obtain ⟨rfl, rfl⟩ := ih ys hx.2 hy.2 eq.2
      simp [eq.1]

/-- A successful kernel match between nominal heads requires *both*
    names to agree. Member identifiers are dot-free; modules need not be. -/
theorem matchHolTy_nominal {m n m' n' : String} {fuel : Nat} {env env' : List (String × HolTy)}
    {xs ys : List HolTy} (hm : '$' ∉ m.toList) (hm' : '$' ∉ m'.toList)
    (hn : '.' ∉ n.toList) (hn' : '.' ∉ n'.toList)
    (ok : matchHolTy fuel env (.adt (holQualifiedName (qualifyName m false n)) xs)
      (.adt (holQualifiedName (qualifyName m' false n')) ys) = some env') : m = m' ∧ n = n' := by
  rw [holQualifiedName_qualify _ _ hm, holQualifiedName_qualify _ _ hm'] at ok
  cases fuel with
  | zero => contradiction
  | succ =>
    rw [matchHolTy] at ok
    split at ok
    next h =>
      have hRev := congrArg (fun s : String => s.toList.reverse) (eq_of_beq h)
      simp only [String.toList_append, List.reverse_append, List.append_assoc] at hRev
      have hN : '.' ∉ n.toList.reverse := by simpa using hn
      have hN' : '.' ∉ n'.toList.reverse := by simpa using hn'
      obtain ⟨hnn, hmm⟩ := split_member _ _ m.toList.reverse m'.toList.reverse hN hN' hRev
      exact ⟨String.toList_injective (List.reverse_inj.mp hmm), String.toList_injective (List.reverse_inj.mp hnn)⟩
    next => contradiction

/-! ### 1. Fail-Closed Fuel Exhaustion Guarantees -/

theorem inferTyToHol_fuel_zero_err (s : Subst) (t : InferTy) :
    ∃ msg, inferTyToHol 0 s t = .error msg :=
  ⟨_, rfl⟩

theorem freeVarNamesChecked_fuel_zero_err (t : HolTerm) :
    ∃ msg, freeVarNamesChecked 0 t = .error msg := by
  simp [freeVarNamesChecked, freeVarTypesChecked, bind, Except.bind]

theorem texprToHol_fuel_zero_err (tm : TModule) (env : List (String × HolTerm))
    (used : List String) (e : TExpr) :
    ∃ msg, texprToHol 0 tm env used e = .error msg :=
  ⟨_, rfl⟩

theorem collectExprVCs_fuel_zero_err (tm : TModule) (caller : TFn) (callerDecH : Option HolTerm)
    (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy))
    (pathHyps : List HolTerm) (e : TExpr) :
    ∃ msg, collectExprVCs 0 tm caller callerDecH preconds env allBinders extraBinders pathHyps e = .error msg :=
  ⟨_, rfl⟩

/-! ### 2. Lifetime & Copy Erasure + Fail-Closed Unsupported Forms -/

theorem texprToHol_borrow_erased (fuel : Nat) (tm : TModule) (env : List (String × HolTerm))
    (used : List String) (target : TExpr) (ty : InferTy) (sp : Span) :
    texprToHol (fuel + 1) tm env used (.borrow target ty sp) =
    texprToHol fuel tm env used target := rfl

theorem texprToHol_copy_erased (fuel : Nat) (tm : TModule) (env : List (String × HolTerm))
    (used : List String) (target : TExpr) (isExplicit : Bool) (ty : InferTy) (sp : Span) :
    texprToHol (fuel + 1) tm env used (.copyExpr target isExplicit ty sp) =
    texprToHol fuel tm env used target := rfl

theorem texprToHol_rejects_foreign (fuel : Nat) (tm : TModule) (env : List (String × HolTerm))
    (used : List String) (fnName cSym : String) (ty : InferTy) (sp : Span) :
    ∃ msg, texprToHol (fuel + 1) tm env used (.foreignRef fnName cSym ty sp) = .error msg :=
  ⟨_, rfl⟩

theorem collectExprVCs_rejects_foreign (fuel : Nat) (tm : TModule) (caller : TFn)
    (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName cSym : String) (ty : InferTy) (sp : Span) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller callerDecH preconds env allBinders extraBinders pathHyps
        (.foreignRef fnName cSym ty sp) = .error msg :=
  ⟨_, rfl⟩

theorem collectExprVCs_rejects_shell_builtin (fuel : Nat) (tm : TModule) (caller : TFn)
    (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (op : BuiltinOp) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hShell : op.requiresShellLayer = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller callerDecH preconds env allBinders extraBinders pathHyps
        (.builtinRef op ts ty sp) = .error msg := by
  simp [collectExprVCs, collectExprVCsAux, hShell]

/-- First-class reference to ANY trapping builtin (`Int.quot`, `Array.get`, `Byte.add`, etc.)
    is ALWAYS rejected by `collectExprVCs` (prevents `HOL-0-2`). -/
theorem collectExprVCs_rejects_first_class_trapping_builtin (fuel : Nat) (tm : TModule)
    (caller : TFn) (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (op : BuiltinOp) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hTrap : op.canTrap = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller callerDecH preconds env allBinders extraBinders pathHyps
        (.builtinRef op ts ty sp) = .error msg := by
  cases hShell : op.requiresShellLayer <;> simp [collectExprVCs, collectExprVCsAux, hShell, hTrap]

/-- First-class reference to ANY local function carrying a `requires` precondition
    is ALWAYS rejected by `collectExprVCs` (prevents `HOL-0-4`). -/
theorem collectExprVCs_rejects_first_class_requires_fn (fuel : Nat) (tm : TModule)
    (caller : TFn) (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName : String) (f : TFn) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hFind : tm.functions.find? (fun g => g.name == fnName) = some f)
    (hPre : preconds.any (fun p => p.fnName == f.displayName) = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller callerDecH preconds env allBinders extraBinders pathHyps
        (.topRef fnName ts ty sp) = .error msg := by
  simp [collectExprVCs, collectExprVCsAux, hFind, hPre]

/-- First-class reference to ANY local function carrying a `decreases` measure
    is ALWAYS rejected by `collectExprVCs`. -/
theorem collectExprVCs_rejects_first_class_decreases_fn (fuel : Nat) (tm : TModule)
    (caller : TFn) (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName : String) (f : TFn) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hFind : tm.functions.find? (fun g => g.name == fnName) = some f)
    (hDec : f.decreases.isSome = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller callerDecH preconds env allBinders extraBinders pathHyps
        (.topRef fnName ts ty sp) = .error msg := by
  cases hPre : preconds.any (fun p => p.fnName == f.displayName) <;>
    simp [collectExprVCs, collectExprVCsAux, hFind, hPre, hDec]

/-- First-class reference to any external/imported function is ALWAYS rejected in Layer 1. -/
theorem collectExprVCs_rejects_imported_first_class_fn (fuel : Nat) (tm : TModule)
    (caller : TFn) (callerDecH : Option HolTerm) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName : String) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hNone : tm.functions.find? (fun g => g.name == fnName) = none) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller callerDecH preconds env allBinders extraBinders pathHyps
        (.topRef fnName ts ty sp) = .error msg := by
  simp [collectExprVCs, collectExprVCsAux, hNone]

/-! ### 3. Binder Shadowing & Well-Typedness of `HolTerm.inByte` -/

theorem dropShadowed_removes (names : List String) (env : List (String × HolTerm))
    (k : String) (v : HolTerm) (hMem : (k, v) ∈ dropShadowed names env) :
    k ∉ names := by
  simp [dropShadowed] at hMem
  exact hMem.2

theorem holTerm_inByte_well_typed (n : Nat) (t : HolTerm)
    (ht : holTermTyInChecked n none t = .ok .byte) :
    holTermTyInChecked (n + 3) none (HolTerm.inByte t) = .ok .bool := by
  cases n with
  | zero => simp [holTermTyInChecked] at ht
  | succ n' =>
    have hConst : holTermTyInChecked (n' + 1) none (.const "Byte.toInt" (.arrow .byte .int)) = .ok (.arrow .byte .int) := rfl
    have hByte : holTermTyInChecked (n' + 2) none (HolTerm.byteToInt t) = .ok .int := by
      unfold HolTerm.byteToInt
      rw [holTermTyInChecked]
      simp [bind, Except.bind, hConst, ht, BEq.beq, HolTy.beq]
    have hInt0 : holTermTyInChecked (n' + 2) none (.intLit 0) = .ok .int := rfl
    have hInt255 : holTermTyInChecked (n' + 2) none (.intLit 255) = .ok .int := rfl
    have hLe1 : holTermTyInChecked (n' + 3) none (.le (.intLit 0) (HolTerm.byteToInt t)) = .ok .bool := by
      rw [holTermTyInChecked]
      simp [bind, Except.bind, hInt0, hByte, BEq.beq, HolTy.beq]
    have hLe2 : holTermTyInChecked (n' + 3) none (.le (HolTerm.byteToInt t) (.intLit 255)) = .ok .bool := by
      rw [holTermTyInChecked]
      simp [bind, Except.bind, hByte, hInt255, BEq.beq, HolTy.beq]
    unfold HolTerm.inByte
    rw [holTermTyInChecked]
    simp [bind, Except.bind, hLe1, hLe2, BEq.beq, HolTy.beq]

/-! ### 4. Closedness of Exported Definitions & Proof Obligations -/

/-- Every successfully exported `HolFnDef` has zero unbound free variables outside its
    parameter list (directly rules out `HOL-0-6`-style free-variable leaks). -/
theorem exportFnDef_body_closed (tm : TModule) (preconds : List FnPrecond) (f : TFn) (d : HolFnDef)
    (hOk : exportFnDef tm preconds f = .ok d) :
    ∃ fvs, freeVarNamesChecked 1024 d.body = .ok fvs ∧
      ∀ v ∈ fvs, v ∈ d.params.map Prod.fst := by
  unfold exportFnDef at hOk
  simp only [bind, Except.bind] at hOk
  split at hOk
  · simp at hOk
  · split at hOk
    · simp at hOk
    · split at hOk
      · simp at hOk
      · split at hOk
        · simp at hOk
        · split at hOk
          · simp at hOk
          · split at hOk
            · simp at hOk
            · rename_i _ _ _ _ _ _ _ _ _ _ _ _ fvs hFvs
              split at hOk
              · simp at hOk
              · rename_i hFind
                all_goals try (split at hOk <;> first | (simp at hOk; done) | skip)
                all_goals try (split at hOk <;> first | (simp at hOk; done) | skip)
                all_goals try (split at hOk <;> first | (simp at hOk; done) | skip)
                all_goals try (split at hOk <;> first | (simp at hOk; done) | skip)
                all_goals
                  simp only [Except.ok.injEq] at hOk
                  subst hOk
                  refine ⟨fvs, hFvs, ?_⟩
                  intro v hv
                  have hFalse := List.find?_eq_none.mp hFind v hv
                  simpa using hFalse

/-- Helper: if `mapM` succeeds and every item satisfies `P`, then every output satisfies `P`. -/
private theorem mapM_except_all {α β ε : Type} (f : α -> Except ε β) (P : β -> Prop)
    (hStep : ∀ a b, f a = .ok b -> P b) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys -> ∀ y ∈ ys, P y
  | [], ys, hOk => by
    simp [List.mapM, List.mapM.loop, pure, Except.pure] at hOk
    subst hOk
    intro _ h; cases h
  | x :: xs, ys, hOk => by
    rw [List.mapM_cons] at hOk
    simp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hx : f x with
    | error e => simp [hx] at hOk
    | ok y =>
      simp only [hx] at hOk
      cases hxs : xs.mapM f with
      | error e => simp [hxs] at hOk
      | ok ys' =>
        simp only [hxs, Except.ok.injEq] at hOk
        subst hOk
        intro z hz
        cases hz with
        | head => exact hStep x y hx
        | tail _ hMem => exact mapM_except_all f P hStep xs ys' hxs z hMem

/-- Helper: if `foldlM` over `Except` preserves `P` on all elements of `acc`, then its final
    output list satisfies `P` on every element. -/
private theorem foldlM_except_all {α β ε : Type}
    (step : List β -> α -> Except ε (List β)) (P : β -> Prop)
    (hPres : ∀ acc a acc', (∀ b ∈ acc, P b) -> step acc a = .ok acc' -> ∀ b ∈ acc', P b) :
    ∀ (xs : List α) (init fin : List β),
      (∀ b ∈ init, P b) -> xs.foldlM step init = .ok fin -> ∀ b ∈ fin, P b
  | [], init, fin, hInit, hOk => by
    simp [List.foldlM, pure, Except.pure] at hOk
    subst hOk
    exact hInit
  | x :: xs, init, fin, hInit, hOk => by
    simp only [List.foldlM, bind, Except.bind] at hOk
    cases hStep : step init x with
    | error e => simp [hStep] at hOk
    | ok mid =>
      simp only [hStep] at hOk
      exact foldlM_except_all step P hPres xs mid fin (hPres init x mid hInit hStep) hOk

private theorem of_ite_error {c : Prop} [Decidable c] {ε α : Type} {m : ε} {x : Except ε α} {y : α}
    (h : (if c then .error m else x) = .ok y) : x = .ok y := by
  by_cases hc : c
  · simp [hc] at h
  · simpa [hc] using h

private theorem exportMarkedModule_obligations_closed (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hOk : exportMarkedModule tm preconds {} = .ok exp) :
    ∀ vc ∈ exp.obligations, freeVarNamesChecked 1024 vc.goal = .ok [] := by
  unfold exportMarkedModule at hOk
  simp only [bind, Except.bind] at hOk
  replace hOk := of_ite_error hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · simp at hOk
        · split at hOk
          · simp at hOk
          · split at hOk
            · simp at hOk
            · split at hOk
              · simp only [Except.ok.injEq] at hOk
                subst hOk
                intro _ h; cases h
              · split at hOk
                · simp at hOk
                · rename_i _ _ _ _ _ _ _ _ _ obls hObls
                  simp only [Except.ok.injEq] at hOk
                  subst hOk
                  refine foldlM_except_all _ (fun vc => freeVarNamesChecked 1024 vc.goal = .ok [])
                    ?_ tm.functions [] obls (by intro _ h; cases h) hObls
                  intro acc f acc' hAcc hStep
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals try (split at hStep <;> first | (simp at hStep; done) | skip)
                  all_goals
                    rename_i numbered hNum
                    simp only [Except.ok.injEq] at hStep
                    subst hStep
                    have hNumClosed :
                        ∀ vc ∈ numbered, freeVarNamesChecked 1024 vc.goal = .ok [] := by
                      refine mapM_except_all _ (fun vc => freeVarNamesChecked 1024 vc.goal = .ok [])
                        ?_ _ numbered hNum
                      intro pair vc hItem
                      try simp only [bind, Except.bind] at hItem
                      split at hItem
                      · cases hItem
                      split at hItem
                      · cases hItem
                      · rename_i strayFvs hFvs
                        split at hItem
                        · cases hItem
                        · rename_i hNotNonEmpty
                          simp only [Except.ok.injEq] at hItem
                          subst hItem
                          have hEmpty : strayFvs = [] := by
                            cases strayFvs with
                            | nil => rfl
                            | cons _ _ => simp at hNotNonEmpty
                          simpa [hEmpty] using hFvs
                    intro vc hMem
                    rcases List.mem_append.mp hMem with hLeft | hRight
                    · exact hAcc vc hLeft
                    · exact hNumClosed vc hRight

/-- Every proof obligation emitted by `exportModuleToHol` is completely closed
    (zero unbound free variables in `vc.goal`). -/
theorem exportModuleToHol_obligations_closed (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hOk : exportModuleToHol tm preconds = .ok exp) :
    ∀ vc ∈ exp.obligations, freeVarNamesChecked 1024 vc.goal = .ok [] :=
  exportMarkedModule_obligations_closed _ preconds exp hOk

private theorem exportMarkedModule_non_core_no_obligations (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hLayer : tm.layer ≠ .core)
    (hOk : exportMarkedModule tm preconds {} = .ok exp) :
    exp.obligations = [] := by
  unfold exportMarkedModule at hOk
  have hNe : (tm.layer != .core) = true := by
    cases h : tm.layer
    · exact absurd h hLayer
    · rfl
    · rfl
    · rfl
  simp only [hNe, ↓reduceIte, bind, Except.bind] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · simp at hOk
          · split at hOk
            · simp at hOk
            · split at hOk
              · simp at hOk
              · simp only [Except.ok.injEq] at hOk
                subst hOk
                rfl

/-- Layer 2 (`format`) modules export with zero mandatory obligations. -/
theorem exportModuleToHol_non_core_no_obligations (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hLayer : tm.layer ≠ .core)
    (hOk : exportModuleToHol tm preconds = .ok exp) :
    exp.obligations = [] := by
  unfold exportModuleToHol exportModuleToHolWithOpts at hOk
  refine exportMarkedModule_non_core_no_obligations _ preconds exp ?_ hOk
  unfold TModule.withContainerMakers
  exact hLayer

/-- Fail-closed `requires` boundary walk: at fuel 0, `findRequiresBoundaryViolationExpr`
    returns a boundary violation rather than failing open (`none`). -/
theorem findRequiresBoundaryViolationExpr_fuel_zero_blocks (fnSpan : Span)
    (upstreamPreconds : List (String × FnPrecond)) (e : TExpr) :
    ∃ msg, findRequiresBoundaryViolationExpr fnSpan upstreamPreconds 0 e = some (msg, fnSpan) :=
  ⟨_, rfl⟩

/-! ### 5. Semantic Soundness of `BuiltinOp.canTrap` Against `Eval.lean` -/

/-- Map every pure unary `BuiltinOp` to its `CoreUnOp` (mirroring `Lower.lean`). -/
def builtinToCoreUnOp? : BuiltinOp -> Option CoreUnOp
  | .assertCond => some .assertCond
  | .intBitNot w => some (.intBitNot w)
  | .intCountOnes w => some (.intCountOnes w)
  | .intLeadingZeros w => some (.intLeadingZeros w)
  | .intTrailingZeros w => some (.intTrailingZeros w)
  | .int32FromInt => some .int32FromInt
  | .int32ToInt => some .int32ToInt
  | .int32WrapFromInt => some .int32WrapFromInt
  | .int32FromUInt32 => some .int32FromUInt32
  | .uint32FromInt => some .uint32FromInt
  | .uint32ToInt => some .uint32ToInt
  | .uint32WrapFromInt => some .uint32WrapFromInt
  | .uint32FromInt32 => some .uint32FromInt32
  | .uint64FromInt => some .uint64FromInt
  | .uint64ToInt => some .uint64ToInt
  | .uint64WrapFromInt => some .uint64WrapFromInt
  | .uint64WrapToInt => some .uint64WrapToInt
  | .floatAbs => some .floatAbs
  | .floatSqrt => some .floatSqrt
  | .floatFromInt => some .floatFromInt
  | .floatToFloat32 => some .floatToFloat32
  | .floatToInt => some .floatToInt
  | .floatToBits => some .floatToBits
  | .floatFromBits => some .floatFromBits
  | .float32Abs => some .float32Abs
  | .float32Sqrt => some .float32Sqrt
  | .float32FromInt => some .float32FromInt
  | .float32FromFloat => some .floatToFloat32
  | .float32ToFloat => some .float32ToFloat
  | .float32ToInt => some .float32ToInt
  | .float32ToBits => some .float32ToBits
  | .float32FromBits => some .float32FromBits
  | .floatMathUn isF32 mop => some (.floatMathUn isF32 mop)
  | .vecLength dim => some (.vecLength dim)
  | .byteFromInt => some .byteFromInt
  | .byteToInt => some .byteToInt
  | .byteWrapFromInt => some .byteWrapFromInt
  | .charFromInt => some .charFromInt
  | .charToInt => some .charToInt
  | .stringLength => some .stringLength
  | .stringFromInt => some .stringFromInt
  | .stringFromFloat => some .stringFromFloat
  | .stringFromBool => some .debugScalar
  | .floatParse => some .floatParse
  | .stringFromUtf8 => some .stringFromUtf8
  | .stringFromUtf8Lossy => some .stringFromUtf8Lossy
  | .stringAsSlice => some .stringAsSlice
  | .stringAsBytes => some .stringAsBytes
  | .stringToBytes => some .stringToBytes
  | .strSliceLen => some .strSliceLen
  | .strSliceToString => some .strSliceToString
  | .strSliceAsBytes => some .strSliceAsBytes
  | .strSliceToBytes => some .strSliceToBytes
  | .arrayLength => some .arrayLength
  | .arrayAsSlice => some .arrayAsSlice
  | .sliceLen => some .sliceLen
  | .sliceToArray => some .sliceToArray
  | .boxNew => some .boxNew
  | .boxUnbox => some .boxUnbox
  | .boxGet => some .boxGet
  | .arenaNew => some .arenaNew
  | .arenaLen => some .arenaLen
  | .arenaIdIndex => some .arenaIdIndex
  | .slotMapNew => some .slotMapNew
  | .slotMapLen => some .slotMapLen
  | .compactSlotMapNew => some .compactSlotMapNew
  | .compactSlotMapLen => some .compactSlotMapLen
  | .secMapNew => some .secMapNew
  | .secMapClear => some .secMapClear
  | .secMapLen => some .secMapLen
  | .compactSecMapNew => some .compactSecMapNew
  | .compactSecMapClear => some .secMapClear
  | .compactSecMapLen => some .secMapLen
  | .gcArenaNew => some .gcArenaNew
  | .gcArenaLen => some .gcArenaLen
  | .gcIdIndex => some .gcIdIndex
  | _ => none

/-- Map every pure binary `BuiltinOp` to its `CoreBinOp` (mirroring `Lower.lean`). -/
def builtinToCoreBinOp? : BuiltinOp -> Option CoreBinOp
  | .intWrapAdd w => some (.intWrapAdd w)
  | .intWrapSub w => some (.intWrapSub w)
  | .intWrapMul w => some (.intWrapMul w)
  | .intBitAnd w => some (.intBitAnd w)
  | .intBitOr w => some (.intBitOr w)
  | .intBitXor w => some (.intBitXor w)
  | .intShl w => some (.intShl w)
  | .intLshr w => some (.intLshr w)
  | .intAshr w => some (.intAshr w)
  | .intRotl w => some (.intRotl w)
  | .intRotr w => some (.intRotr w)
  | .int32Quot => some .int32Quot
  | .int32Rem => some .int32Rem
  | .int32Compare => some (.fixedCompare .i32)
  | .uint32Compare => some (.fixedCompare .u32)
  | .uint64Compare => some (.fixedCompare .u64)
  | .floatCompare => some .floatCompare
  | .float32Compare => some .float32Compare
  | .floatMathBin isF32 mop => some (.floatMathBin isF32 mop)
  | .vecScale dim => some (.vecScale dim)
  | .vecDot dim => some (.vecDot dim)
  | .vec3Cross => some .vec3Cross
  | .byteCompare => some .byteCompare
  | .charCompare => some .charCompare
  | .intQuot => some .intQuot
  | .intRem => some .intRem
  | .intCompare => some .intCompare
  | .boolCompare => some .boolCompare
  | .unitCompare => some .unitCompare
  | .stringAppend => some .stringAppend
  | .stringAppendSlice => some .stringAppendSlice
  | .stringPushChar => some .stringPushChar
  | .stringCompare => some .stringCompare
  | .stringByteAt => some .stringByteAt
  | .strSliceByteAt => some .strSliceByteAt
  | .strSliceCompare => some .strSliceCompare
  | .arrayGet => some .arrayGet
  | .arrayPush => some .arrayPush
  | .arrayAppend => some .arrayAppend
  | .arrayAppendSlice => some .arrayAppendSlice
  | .arrayReplicate => some .arrayReplicate
  | .sliceGet => some .sliceGet
  | .arenaAlloc => some .arenaAlloc
  | .arenaGet => some .arenaGet
  | .arenaIdCompare => some .arenaIdCompare
  | .slotMapInsert => some .slotMapInsert
  | .slotIdCompare => some .slotIdCompare
  | .compactSlotMapInsert => some .compactSlotMapInsert
  | .compactSlotIdCompare => some .compactSlotIdCompare
  | .gcArenaAlloc => some .gcArenaAlloc
  | .gcArenaGet => some .gcArenaGet
  | .gcIdCompare => some .gcIdCompare
  | _ => none

/-- Map every `CorePrimOp`-lowered `BuiltinOp` to its `CorePrimOp` (mirroring `Lower.lean`). -/
def builtinToCorePrimOp? : BuiltinOp -> Option CorePrimOp
  | .vecNew dim => some (.vecNew dim)
  | .arenaTryGet => some .arenaTryGet
  | .arenaNext => some .arenaNext
  | .slotMapGet => some .slotMapGet
  | .slotMapNext => some .slotMapNext
  | .slotMapSet => some .slotMapSet
  | .slotMapUpdate => some .slotMapUpdate
  | .slotMapRemove => some .slotMapRemove
  | .slotMapDrain => some .slotMapDrain
  | .compactSlotMapGet => some .compactSlotMapGet
  | .compactSlotMapNext => some .compactSlotMapNext
  | .compactSlotMapSet => some .compactSlotMapSet
  | .compactSlotMapUpdate => some .compactSlotMapUpdate
  | .compactSlotMapRemove => some .compactSlotMapRemove
  | .compactSlotMapDrain => some .compactSlotMapDrain
  | .secMapSet => some .secMapSet
  | .secMapGet => some .secMapGet
  | .secMapRemove => some .secMapRemove
  | .compactSecMapSet => some .compactSecMapSet
  | .compactSecMapGet => some .compactSecMapGet
  | .compactSecMapRemove => some .compactSecMapRemove
  | .gcArenaTryGet => some .gcArenaTryGet
  | .gcArenaSet => some .gcArenaSet
  | .gcArenaCompact => some .gcArenaCompact
  | .parJoin => some .parJoin
  | .parMap => some .parMap
  | .taskScope => some .taskScope
  | .taskScopeWith => some .taskScopeWith
  | .taskSpawn => some .taskSpawn
  | .chanSelect2 => some .chanSelect2
  | .chanSelect2Timeout => some .chanSelect2Timeout
  | .consoleReadLineCancel => some .consoleReadLineCancel
  | .processRunCancel => some .processRunCancel
  | .processRunBytes => some .processRunBytes
  | .processSpawn => some .processSpawn
  | .processWriteStdin => some .processWriteStdin
  | .processCloseStdin => some .processCloseStdin
  | .processReadStdout => some .processReadStdout
  | .processReadStderr => some .processReadStderr
  | .processKill => some .processKill
  | .processWaitCancel => some .processWaitCancel
  | .processClose => some .processClose
  | .dirCwd => some .dirCwd
  | .fileIsDir => some .fileIsDir
  | .fileStat => some .fileStat
  | .fileSeek => some .fileSeek
  | .fileTryLock => some .fileTryLock
  | .envAll => some .envAll
  | .trapCatchPure => some .trapCatchPure
  | .arrayPop => some .arrayPop
  | .arrayReplace => some .arrayReplace
  | .arraySlice => some .arraySlice
  | .arrayTrySlice => some .arrayTrySlice
  | .sliceTryGet => some .sliceTryGet
  | .sliceSub => some .sliceSub
  | .sliceTrySub => some .sliceTrySub
  | .stringSlice => some .stringSlice
  | .stringTrySlice => some .stringTrySlice
  | .strSliceSub => some .strSliceSub
  | .strSliceTrySub => some .strSliceTrySub
  | .strSliceCharAt => some .strSliceCharAt
  | _ => none

/-- **100% `CorePrimOp` Coverage:** Every single constructor of `CorePrimOp` is covered by
    `builtinToCorePrimOp?` (ensures no `CorePrimOp` can ever be silently omitted from our
    `BuiltinOp.canTrap` soundness theorem!). -/
theorem corePrimOp_covered_by_builtinToCorePrimOp (pop : CorePrimOp) :
    ∃ op : BuiltinOp, builtinToCorePrimOp? op = some pop := by
  cases pop with
  | vecNew dim => exact ⟨.vecNew dim, rfl⟩
  | arenaTryGet => exact ⟨.arenaTryGet, rfl⟩
  | arenaNext => exact ⟨.arenaNext, rfl⟩
  | slotMapGet => exact ⟨.slotMapGet, rfl⟩
  | slotMapNext => exact ⟨.slotMapNext, rfl⟩
  | slotMapSet => exact ⟨.slotMapSet, rfl⟩
  | slotMapUpdate => exact ⟨.slotMapUpdate, rfl⟩
  | slotMapRemove => exact ⟨.slotMapRemove, rfl⟩
  | slotMapDrain => exact ⟨.slotMapDrain, rfl⟩
  | compactSlotMapGet => exact ⟨.compactSlotMapGet, rfl⟩
  | compactSlotMapNext => exact ⟨.compactSlotMapNext, rfl⟩
  | compactSlotMapSet => exact ⟨.compactSlotMapSet, rfl⟩
  | compactSlotMapUpdate => exact ⟨.compactSlotMapUpdate, rfl⟩
  | compactSlotMapRemove => exact ⟨.compactSlotMapRemove, rfl⟩
  | compactSlotMapDrain => exact ⟨.compactSlotMapDrain, rfl⟩
  | secMapSet => exact ⟨.secMapSet, rfl⟩
  | secMapGet => exact ⟨.secMapGet, rfl⟩
  | secMapRemove => exact ⟨.secMapRemove, rfl⟩
  | compactSecMapSet => exact ⟨.compactSecMapSet, rfl⟩
  | compactSecMapGet => exact ⟨.compactSecMapGet, rfl⟩
  | compactSecMapRemove => exact ⟨.compactSecMapRemove, rfl⟩
  | gcArenaTryGet => exact ⟨.gcArenaTryGet, rfl⟩
  | gcArenaSet => exact ⟨.gcArenaSet, rfl⟩
  | gcArenaCompact => exact ⟨.gcArenaCompact, rfl⟩
  | parJoin => exact ⟨.parJoin, rfl⟩
  | parMap => exact ⟨.parMap, rfl⟩
  | taskScope => exact ⟨.taskScope, rfl⟩
  | taskScopeWith => exact ⟨.taskScopeWith, rfl⟩
  | taskSpawn => exact ⟨.taskSpawn, rfl⟩
  | chanSelect2 => exact ⟨.chanSelect2, rfl⟩
  | chanSelect2Timeout => exact ⟨.chanSelect2Timeout, rfl⟩
  | consoleReadLineCancel => exact ⟨.consoleReadLineCancel, rfl⟩
  | processRunCancel => exact ⟨.processRunCancel, rfl⟩
  | processRunBytes => exact ⟨.processRunBytes, rfl⟩
  | processSpawn => exact ⟨.processSpawn, rfl⟩
  | processWriteStdin => exact ⟨.processWriteStdin, rfl⟩
  | processCloseStdin => exact ⟨.processCloseStdin, rfl⟩
  | processReadStdout => exact ⟨.processReadStdout, rfl⟩
  | processReadStderr => exact ⟨.processReadStderr, rfl⟩
  | processKill => exact ⟨.processKill, rfl⟩
  | processWaitCancel => exact ⟨.processWaitCancel, rfl⟩
  | processClose => exact ⟨.processClose, rfl⟩
  | dirCwd => exact ⟨.dirCwd, rfl⟩
  | fileIsDir => exact ⟨.fileIsDir, rfl⟩
  | fileStat => exact ⟨.fileStat, rfl⟩
  | fileSeek => exact ⟨.fileSeek, rfl⟩
  | fileTryLock => exact ⟨.fileTryLock, rfl⟩
  | envAll => exact ⟨.envAll, rfl⟩
  | trapCatchPure => exact ⟨.trapCatchPure, rfl⟩
  | arrayPop => exact ⟨.arrayPop, rfl⟩
  | arrayReplace => exact ⟨.arrayReplace, rfl⟩
  | arraySlice => exact ⟨.arraySlice, rfl⟩
  | arrayTrySlice => exact ⟨.arrayTrySlice, rfl⟩
  | sliceTryGet => exact ⟨.sliceTryGet, rfl⟩
  | sliceSub => exact ⟨.sliceSub, rfl⟩
  | sliceTrySub => exact ⟨.sliceTrySub, rfl⟩
  | stringSlice => exact ⟨.stringSlice, rfl⟩
  | stringTrySlice => exact ⟨.stringTrySlice, rfl⟩
  | strSliceSub => exact ⟨.strSliceSub, rfl⟩
  | strSliceTrySub => exact ⟨.strSliceTrySub, rfl⟩
  | strSliceCharAt => exact ⟨.strSliceCharAt, rfl⟩

/-- Machine 64-bit container-length and handle-index bound matching `runtime/xylem_rt.c:151,453`:
    - `String`: `utf8ByteSize < i64Max.toNat` (`≤ INT64_MAX - 1`, leaving room for the C NUL terminator),
    - `StrSlice`: `toUTF8.size ≤ i64Max.toNat`,
    - `Array` / `Slice` / `Arena` / `GcArena`: `length ≤ i64Max.toNat`,
    - `ArenaId` / `GcId`: `inI64Range idx = true`,
    - `SlotMap` / `CompactSlotMap`: `slots.length ≤ i64Max.toNat`, `liveLen ≤ i64Max.toNat`,
      and every freelist index fits in `i64` (`≤ i64Max.toNat`),
    - `SecondaryMap`: `slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat`,
    - All scalar and structured values satisfy this unconditionally (`True`). -/
def ValFitsI64Len : Val -> Prop
  | .string s => s.utf8ByteSize < i64Max.toNat
  | .strSlice s => s.utf8ByteSize ≤ i64Max.toNat
  | .array es => es.length ≤ i64Max.toNat
  | .slice es => es.length ≤ i64Max.toNat
  | .arena _ es => es.length ≤ i64Max.toNat
  | .arenaId _ idx => inI64Range idx = true
  | .gcArena _ es => es.length ≤ i64Max.toNat
  | .gcId _ idx => inI64Range idx = true
  | .slotMap _ slots freeList liveLen =>
      slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat ∧ ∀ i ∈ freeList, i ≤ i64Max.toNat
  | .compactSlotMap _ slots freeList liveLen =>
      slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat ∧ ∀ i ∈ freeList, i ≤ i64Max.toNat
  | .secondaryMap _ slots liveLen => slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat
  | _ => True

/-- **Non-Vacuity Witness (`REG-S1A-4`):** Proves `ValFitsI64Len` is inhabited by realistic
    strings, string slices, arrays, slices, arenas, slot maps, secondary maps, GC arenas,
    handles, and scalars. -/
theorem valFitsI64Len_non_vacuity_witness :
    ValFitsI64Len (.string "hello") ∧
    ValFitsI64Len (.strSlice "hello") ∧
    ValFitsI64Len (.array [.int 1, .int 2]) ∧
    ValFitsI64Len (.slice [.int 1]) ∧
    ValFitsI64Len (.arena 1 [.string "node"]) ∧
    ValFitsI64Len (.arenaId 1 0) ∧
    ValFitsI64Len (.gcArena 1 [.int 7]) ∧
    ValFitsI64Len (.gcId 1 0) ∧
    ValFitsI64Len (.slotMap 1 [(0, some (.int 1))] [] 1) ∧
    ValFitsI64Len (.compactSlotMap 1 [(0, some (.int 1))] [] 1) ∧
    ValFitsI64Len (.secondaryMap 1 [(0, some (.int 1))] 1) ∧
    ValFitsI64Len (.int 42) := by
  refine ⟨by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          ⟨by decide, by decide, fun _ h => by cases h⟩,
          ⟨by decide, by decide, fun _ h => by cases h⟩,
          ⟨by decide, by decide⟩,
          trivial⟩

private theorem checkedI64_ofNat_ok_of_le (n : Nat) (h : n ≤ i64Max.toNat) :
    checkedI64 (n : Int) = .ok (n : Int) := by
  have hMax : i64Max = 9223372036854775807 := rfl
  have hMin : i64Min = -9223372036854775808 := rfl
  have hToNat : i64Max.toNat = 9223372036854775807 := by decide
  have hIn : inI64Range (n : Int) = true := by
    unfold inI64Range
    rw [decide_eq_true_eq, hMin, hMax]
    omega
  simp [checkedI64, hIn]

/-- **Inductivity Proof (`REG-S1A-4`):** When an arena has spare capacity (`es.length ≤ u32Max`,
    matching Stage 5 32-bit `ArenaId` index cap in `runtime/xylem_rt.c`), `evalBinary .arenaAlloc`
    succeeds and produces a new arena that STILL satisfies `ValFitsI64Len`! -/
theorem evalBinary_arenaAlloc_preserves_valFitsI64Len (uid : Int) (es : List Val) (rhs : Val)
    (hCap : es.length ≤ u32Max) :
    evalBinary .arenaAlloc (.arena uid es) rhs = .ok (.tuple [.arena uid (es ++ [rhs]), .arenaId uid (Int.ofNat es.length)]) ∧
    ValFitsI64Len (.arena uid (es ++ [rhs])) := by
  have hNotGt : ¬ (es.length > u32Max) := Nat.not_lt.mpr hCap
  have hU32LtI64 : u32Max < i64Max.toNat := by decide
  have hOk := checkedI64_ofNat_ok_of_le es.length (Nat.le_trans hCap (Nat.le_of_lt hU32LtI64))
  constructor
  · simp [evalBinary, hNotGt, hOk]
  · simp [ValFitsI64Len]; omega

private theorem decodeUtf8Strict_go_error_le (fuel idx : Nat) (rem : List Nat)
    (acc : List Char) (badIdx : Nat)
    (h : decodeUtf8Strict.go fuel idx rem acc = .error badIdx) :
    badIdx ≤ idx + rem.length := by
  induction fuel generalizing idx rem acc with
  | zero =>
    simp [decodeUtf8Strict.go] at h
    omega
  | succ fuel' ih =>
    cases rem with
    | nil => simp [decodeUtf8Strict.go] at h
    | cons b0 r0 =>
      simp only [decodeUtf8Strict.go] at h
      split at h
      · have := ih _ _ _ h; simp at this ⊢; omega
      · split at h
        · cases r0 with
          | nil => simp at h; omega
          | cons b1 r1 =>
            simp only at h
            split at h
            · have := ih _ _ _ h; simp at this ⊢; omega
            · injection h with heq; omega
        · split at h
          · cases r0 with
            | nil => simp at h; omega
            | cons b1 r1 =>
              cases r1 with
              | nil => simp at h; omega
              | cons b2 r2 =>
                simp only at h
                split at h <;> (try split at h) <;> (try split at h)
                all_goals first
                  | (have := ih _ _ _ h; simp at this ⊢; omega)
                  | (injection h with heq; omega)
          · split at h
            · cases r0 with
              | nil => simp at h; omega
              | cons b1 r1 =>
                cases r1 with
                | nil => simp at h; omega
                | cons b2 r2 =>
                  cases r2 with
                  | nil => simp at h; omega
                  | cons b3 r3 =>
                    simp only at h
                    split at h <;> (try split at h) <;> (try split at h)
                    all_goals first
                      | (have := ih _ _ _ h; simp at this ⊢; omega)
                      | (injection h with heq; omega)
            · injection h with heq; omega

private theorem decodeUtf8Strict_error_le (bytes : List Nat) (badIdx : Nat)
    (h : decodeUtf8Strict bytes = .error badIdx) :
    badIdx ≤ bytes.length := by
  have hGo := decodeUtf8Strict_go_error_le (bytes.length + 1) 0 bytes [] badIdx h
  omega

private theorem toBytes_length_eq (elems : List Val) (bs : List Nat)
    (h : evalUnary.toBytes elems = some bs) :
    bs.length = elems.length := by
  induction elems generalizing bs with
  | nil =>
    simp [evalUnary.toBytes] at h
    subst h; rfl
  | cons hd tl ih =>
    cases hd <;> simp [evalUnary.toBytes] at h
    cases hRec : evalUnary.toBytes tl with
    | none => simp [hRec] at h
    | some rest =>
      simp [hRec] at h
      subst h
      simp [ih rest hRec]

/-- Exhaustive semantic soundness of `BuiltinOp.canTrap` for unary builtins (including all
    Stage 2–7 slice, secondary-map, GC-arena, and handle-index operations):
    if `op.canTrap = false`, its lowered `CoreUnOp` NEVER returns `.trap` in `evalUnary`
    for ANY 64-bit-bounded runtime value (`ValFitsI64Len v`)! -/
theorem builtinOp_canTrap_sound_unary (ids : ContainerIds) (op : BuiltinOp) (uop : CoreUnOp)
    (hMap : builtinToCoreUnOp? op = some uop) (hNoTrap : op.canTrap = false)
    (v : Val) (hFit : ValFitsI64Len v) (resTy : Ty) (tr : TrapReason) :
    evalUnary uop v resTy ids ≠ .trap tr := by
  cases op <;> simp [builtinToCoreUnOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals try (rename_i w; cases w)
  all_goals
    unfold evalUnary
    dsimp only
    repeat (any_goals first | simp | split)
  · -- `stringLength`
    rename_i s
    have hOk := checkedI64_ofNat_ok_of_le s.utf8ByteSize (Nat.le_of_lt hFit)
    simp [liftIntResult, hOk]
  · -- `stringFromUtf8`
    rename_i _ elems _ bs hTB _ badIdx hDec _ _ hTrap
    have hLe : badIdx ≤ i64Max.toNat := by
      have h1 := decodeUtf8Strict_error_le bs badIdx hDec
      have h2 := toBytes_length_eq elems bs hTB
      exact Nat.le_trans h1 (h2 ▸ hFit)
    have hOk := checkedI64_ofNat_ok_of_le badIdx hLe
    rw [hOk] at hTrap; cases hTrap
  · -- `strSliceLen`
    rename_i s
    have hOk := checkedI64_ofNat_ok_of_le s.utf8ByteSize hFit
    simp [liftIntResult, hOk]
  · -- `arrayLength`
    rename_i elems
    have hOk := checkedI64_ofNat_ok_of_le elems.length hFit
    simp [liftIntResult, hOk]
  · -- `sliceLen`
    rename_i elems
    have hOk := checkedI64_ofNat_ok_of_le elems.length hFit
    simp [liftIntResult, hOk]
  · -- `arenaLen`
    rename_i elems
    have hOk := checkedI64_ofNat_ok_of_le elems.length hFit
    simp [liftIntResult, hOk]
  · -- `arenaIdIndex`
    unfold ValFitsI64Len at hFit
    simp [liftIntResult, checkedI64, hFit]
  · -- `slotMapLen`
    rename_i liveLen
    have hOk := checkedI64_ofNat_ok_of_le liveLen hFit.2.1
    simp [liftIntResult, hOk]
  · -- `compactSlotMapLen`
    rename_i liveLen
    have hOk := checkedI64_ofNat_ok_of_le liveLen hFit.2.1
    simp [liftIntResult, hOk]
  · -- `secMapLen`
    rename_i liveLen
    have hOk := checkedI64_ofNat_ok_of_le liveLen hFit.2
    simp [liftIntResult, hOk]
  · -- `compactSecMapLen`
    rename_i liveLen
    have hOk := checkedI64_ofNat_ok_of_le liveLen hFit.2
    simp [liftIntResult, hOk]
  · -- `gcArenaLen`
    rename_i elems
    have hOk := checkedI64_ofNat_ok_of_le elems.length hFit
    simp [liftIntResult, hOk]
  · -- `gcIdIndex`
    unfold ValFitsI64Len at hFit
    simp [liftIntResult, checkedI64, hFit]

/-- The unary guarantee also holds for `evalExpr`, including the ID reservation
    for a new container. Like packed indices below, the ID space must have room. -/
theorem builtinOp_canTrap_sound_unary_expr (prog : CoreProgram) (budget : Nat)
    (ids next : ContainerIds) (env : ValEnv) (op : BuiltinOp) (uop : CoreUnOp)
    (hMap : builtinToCoreUnOp? op = some uop) (hNoTrap : op.canTrap = false)
    (arg : Atom) (v : Val) (hArg : evalAtom env arg = .ok v) (hFit : ValFitsI64Len v)
    (hAvail : ids.advance uop = some next) (resTy : Ty) (tr : TrapReason) :
    evalExpr (budget + 1) prog ids env (.unary uop arg resTy) ≠ .trap tr := by
  have h := builtinOp_canTrap_sound_unary ids op uop hMap hNoTrap v hFit resTy tr
  simp only [evalExpr, hArg, hAvail]
  cases he : evalUnary uop v resTy ids <;> simp [he, EvalResult.withIds] at h ⊢
  exact h

/-- Exhaustive semantic soundness of `BuiltinOp.canTrap` for binary builtins (including all
    Stage 2–7 slice, SlotMap, CompactSlotMap, and GcArena operations):
    if `op.canTrap = false`, its lowered `CoreBinOp` NEVER returns `.trap` in `evalBinary`
    for ANY 64-bit-bounded runtime values (`ValFitsI64Len v1`) with spare packed-handle capacity
    (`arenaAlloc`/`slotMapInsert`/`gcArenaAlloc` ≤ `u32Max`, `compactSlotMapInsert` ≤ `16777215`)! -/
theorem builtinOp_canTrap_sound_binary (op : BuiltinOp) (bop : CoreBinOp)
    (hMap : builtinToCoreBinOp? op = some bop) (hNoTrap : op.canTrap = false)
    (v1 v2 : Val) (hFit1 : ValFitsI64Len v1)
    (hArenaCap : op = .arenaAlloc -> ∀ uid es, v1 = .arena uid es -> es.length ≤ u32Max)
    (hSlotCap : op = .slotMapInsert -> ∀ uid slots fl ll, v1 = .slotMap uid slots fl ll -> slots.length ≤ u32Max)
    (hCompactCap : op = .compactSlotMapInsert -> ∀ uid slots fl ll, v1 = .compactSlotMap uid slots fl ll -> slots.length ≤ 16777215)
    (hGcCap : op = .gcArenaAlloc -> ∀ uid es, v1 = .gcArena uid es -> es.length ≤ u32Max)
    (tr : TrapReason) :
    evalBinary bop v1 v2 ≠ .trap tr := by
  cases op <;> simp [builtinToCoreBinOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals try (rename_i w; cases w)
  all_goals
    unfold evalBinary
    dsimp only
    split <;> try simp
  · -- `arenaAlloc`
    rename_i uid elems
    have hLe := hArenaCap rfl uid elems rfl
    have hNotGt : ¬ (elems.length > u32Max) := Nat.not_lt.mpr hLe
    have hU32LtI64 : u32Max < i64Max.toNat := by decide
    have hOk := checkedI64_ofNat_ok_of_le elems.length (Nat.le_trans hLe (Nat.le_of_lt hU32LtI64))
    simp [hNotGt, hOk]
  · -- `slotMapInsert`
    rename_i uid slots freeList liveLen
    cases freeList with
    | cons reuseIdx restFree =>
      dsimp only
      split
      · have hIdxFit : reuseIdx ≤ i64Max.toNat := hFit1.2.2 reuseIdx (List.Mem.head _)
        have hOk := checkedI64_ofNat_ok_of_le reuseIdx hIdxFit
        simp [hOk]
      · simp
    | nil =>
      dsimp only
      have hLe := hSlotCap rfl uid slots [] liveLen rfl
      have hNotGt : ¬ (slots.length > u32Max) := Nat.not_lt.mpr hLe
      have hU32LtI64 : u32Max < i64Max.toNat := by decide
      have hOk := checkedI64_ofNat_ok_of_le slots.length (Nat.le_trans hLe (Nat.le_of_lt hU32LtI64))
      simp [hNotGt, hOk]
  · -- `compactSlotMapInsert`
    rename_i uid slots freeList liveLen
    cases freeList with
    | cons reuseIdx restFree =>
      dsimp only
      split
      · have hIdxFit : reuseIdx ≤ i64Max.toNat := hFit1.2.2 reuseIdx (List.Mem.head _)
        have hOk := checkedI64_ofNat_ok_of_le reuseIdx hIdxFit
        simp [hOk]
      · simp
    | nil =>
      dsimp only
      have hLe := hCompactCap rfl uid slots [] liveLen rfl
      have hNotGt : ¬ (slots.length > 16777215) := Nat.not_lt.mpr hLe
      have h24LtI64 : 16777215 < i64Max.toNat := by decide
      have hOk := checkedI64_ofNat_ok_of_le slots.length (Nat.le_trans hLe (Nat.le_of_lt h24LtI64))
      simp [hNotGt, hOk]
  · -- `gcArenaAlloc`
    rename_i uid elems
    have hLe := hGcCap rfl uid elems rfl
    have hNotGt : ¬ (elems.length > u32Max) := Nat.not_lt.mpr hLe
    have hU32LtI64 : u32Max < i64Max.toNat := by decide
    have hOk := checkedI64_ofNat_ok_of_le elems.length (Nat.le_trans hLe (Nat.le_of_lt hU32LtI64))
    simp [hNotGt, hOk]

/-- Runtime admissibility predicate for arguments to non-trapping `CorePrimOp`s:
    - `Float32` arguments satisfy Xylem's finite-float invariant (`!(isNaN || isInf)`),
    - Closure arguments are ordinary user closures (never an internal `.gcRemapFn` handle,
      which is constructed exclusively inside trapping `GcArena.compact`). -/
def ValSafePrimArg : Val -> Prop
  | .float32 x => (x.isNaN || x.isInf) = false
  | .gcRemapFn _ _ _ => False
  | _ => True

/-- Non-vacuity witness for `ValSafePrimArg`. -/
theorem valSafePrimArg_non_vacuity_witness :
    ValSafePrimArg (.float32 (0.0 : Float32)) ∧
    ValSafePrimArg (.int 1) ∧
    ValSafePrimArg (.closure "f" []) ∧
    ValSafePrimArg (.array [.int 1, .int 2]) := by
  refine ⟨by unfold ValSafePrimArg; decide, trivial, trivial, trivial⟩

private theorem evalCloStep_ne_trap (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (cloVal : Val) (cArgs : List Val) (tr : TrapReason)
    (hSafe : ValSafePrimArg cloVal)
    (hStep : ∀ s env e, step s env e ≠ .trap tr) :
    evalCloStep prog step ids cloVal cArgs ≠ .trap tr := by
  cases cloVal with
  | closure fn caps =>
    unfold evalCloStep
    dsimp only
    split
    · simp
    · split
      · simp
      · exact hStep _ _ _
  | gcRemapFn _ _ _ => cases hSafe
  | _ => simp [evalCloStep]

private theorem evalSlotMapDrainLoop_ne_trap (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (fnVal : Val) (tr : TrapReason)
    (hSafe : ValSafePrimArg fnVal)
    (hStep : ∀ s env e, step s env e ≠ .trap tr) :
    ∀ (slots : List (Int × Option Val)) (acc : Val),
      evalSlotMapDrainLoop prog step ids fnVal slots acc ≠ .trap tr
  | [], _ => by simp [evalSlotMapDrainLoop]
  | (_, none) :: rest, acc => evalSlotMapDrainLoop_ne_trap prog step ids fnVal tr hSafe hStep rest acc
  | (_, some v) :: rest, acc => by
    unfold evalSlotMapDrainLoop
    cases hClo : evalCloStep prog step ids fnVal [acc, v] with
    | ok next acc' => exact evalSlotMapDrainLoop_ne_trap prog step next fnVal tr hSafe hStep rest acc'
    | trap t =>
      intro hEq
      have hEqTr : t = tr := by injection hEq
      subst hEqTr
      exact evalCloStep_ne_trap prog step ids fnVal [acc, v] t hSafe hStep hClo
    | internalError _ => simp
    | outOfSteps => simp

private theorem evalParMapLoop_ne_trap (prog : CoreProgram) (step : EvalStep) (ids : ContainerIds)
    (fVal : Val) (tr : TrapReason)
    (hSafe : ValSafePrimArg fVal)
    (hStep : ∀ s env e, step s env e ≠ .trap tr) :
    ∀ (elems acc : List Val),
      evalParMapLoop prog step ids fVal elems acc ≠ .trap tr
  | [], _ => by simp [evalParMapLoop]
  | x :: xs, acc => by
    unfold evalParMapLoop
    cases hClo : evalCloStep prog step ids fVal [x] with
    | ok next y => exact evalParMapLoop_ne_trap prog step next fVal tr hSafe hStep xs (y :: acc)
    | trap t =>
      intro hEq
      have hEqTr : t = tr := by injection hEq
      subst hEqTr
      exact evalCloStep_ne_trap prog step ids fVal [x] t hSafe hStep hClo
    | internalError _ => simp
    | outOfSteps => simp

/-- **Exhaustive Semantic Soundness of `BuiltinOp.canTrap` for ALL `CorePrimOp`s (`evalPrimCall`):**
    If `op.canTrap = false`, its lowered `CorePrimOp` NEVER returns `.trap` in `evalPrimCall`
    for ANY admissible arguments (`∀ v ∈ argVals, ValSafePrimArg v`) and any non-trapping
    callback evaluation (`∀ s env e, step s env e ≠ .trap tr`)!
    Together with `corePrimOp_covered_by_builtinToCorePrimOp`, this closes the entire
    `.primCall` trap-freedom verification gap across Stage 2–7! -/
theorem builtinOp_canTrap_sound_primCall (prog : CoreProgram)
    (step : EvalStep) (ids : ContainerIds)
    (op : BuiltinOp) (pop : CorePrimOp) (argVals : List Val) (retTy : Ty) (tr : TrapReason)
    (hMap : builtinToCorePrimOp? op = some pop) (hNoTrap : op.canTrap = false)
    (hSafe : ∀ v ∈ argVals, ValSafePrimArg v)
    (hStep : ∀ s env e, step s env e ≠ .trap tr) :
    evalPrimCall prog step ids pop argVals retTy ≠ .trap tr := by
  cases op <;> simp [builtinToCorePrimOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals
    unfold evalPrimCall
    dsimp only
    repeat (any_goals first
      | simp
      | (exact evalCloStep_ne_trap prog step _ _ _ tr (hSafe _ (by simp)) hStep)
      | (exact evalSlotMapDrainLoop_ne_trap prog step ids _ tr (hSafe _ (by simp)) hStep _ _)
      | (exact evalParMapLoop_ne_trap prog step ids _ tr (hSafe _ (by simp)) hStep _ _)
      | split)
  · -- `vecNew 2`
    rename_i x y
    have hx : (x.isNaN || x.isInf) = false := hSafe (.float32 x) (by simp)
    have hy : (y.isNaN || y.isInf) = false := hSafe (.float32 y) (by simp)
    simp [EvalResult.withIds, checkFiniteVec2, hx, hy]
  · -- `vecNew 3`
    rename_i x y z
    have hx : (x.isNaN || x.isInf) = false := hSafe (.float32 x) (by simp)
    have hy : (y.isNaN || y.isInf) = false := hSafe (.float32 y) (by simp)
    have hz : (z.isNaN || z.isInf) = false := hSafe (.float32 z) (by simp)
    simp [EvalResult.withIds, checkFiniteVec3, hx, hy, hz]
  · -- `vecNew 4`
    rename_i x y z w
    have hx : (x.isNaN || x.isInf) = false := hSafe (.float32 x) (by simp)
    have hy : (y.isNaN || y.isInf) = false := hSafe (.float32 y) (by simp)
    have hz : (z.isNaN || z.isInf) = false := hSafe (.float32 z) (by simp)
    have hw : (w.isNaN || w.isInf) = false := hSafe (.float32 w) (by simp)
    simp [EvalResult.withIds, checkFiniteVec4, hx, hy, hz, hw]

end Xylem.Proofs.Core.HolExport
