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

/-! ### 1. Fail-Closed Fuel Exhaustion Guarantees -/

theorem inferTyToHol_fuel_zero_err (s : Subst) (t : InferTy) :
    ∃ msg, inferTyToHol 0 s t = .error msg :=
  ⟨_, rfl⟩

theorem freeVarNamesChecked_fuel_zero_err (t : HolTerm) :
    ∃ msg, freeVarNamesChecked 0 t = .error msg :=
  ⟨_, rfl⟩

theorem texprToHol_fuel_zero_err (tm : TModule) (env : List (String × HolTerm))
    (used : List String) (e : TExpr) :
    ∃ msg, texprToHol 0 tm env used e = .error msg :=
  ⟨_, rfl⟩

theorem collectExprVCs_fuel_zero_err (tm : TModule) (caller : TFn)
    (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy))
    (pathHyps : List HolTerm) (e : TExpr) :
    ∃ msg, collectExprVCs 0 tm caller preconds env allBinders extraBinders pathHyps e = .error msg :=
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
    (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName cSym : String) (ty : InferTy) (sp : Span) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller preconds env allBinders extraBinders pathHyps
        (.foreignRef fnName cSym ty sp) = .error msg :=
  ⟨_, rfl⟩

theorem collectExprVCs_rejects_shell_builtin (fuel : Nat) (tm : TModule) (caller : TFn)
    (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (op : BuiltinOp) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hShell : op.requiresShellLayer = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller preconds env allBinders extraBinders pathHyps
        (.builtinRef op ts ty sp) = .error msg := by
  simp [collectExprVCs, hShell]

/-- First-class reference to ANY trapping builtin (`Int.quot`, `Array.get`, `Byte.add`, etc.)
    is ALWAYS rejected by `collectExprVCs` (prevents `HOL-0-2`). -/
theorem collectExprVCs_rejects_first_class_trapping_builtin (fuel : Nat) (tm : TModule)
    (caller : TFn) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (op : BuiltinOp) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hTrap : op.canTrap = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller preconds env allBinders extraBinders pathHyps
        (.builtinRef op ts ty sp) = .error msg := by
  cases hShell : op.requiresShellLayer <;> simp [collectExprVCs, hShell, hTrap]

/-- First-class reference to ANY local function carrying a `requires` precondition
    is ALWAYS rejected by `collectExprVCs` (prevents `HOL-0-4`). -/
theorem collectExprVCs_rejects_first_class_requires_fn (fuel : Nat) (tm : TModule)
    (caller : TFn) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName : String) (f : TFn) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hFind : tm.functions.find? (fun g => g.name == fnName) = some f)
    (hPre : preconds.any (fun p => p.fnName == f.displayName) = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller preconds env allBinders extraBinders pathHyps
        (.topRef fnName ts ty sp) = .error msg := by
  simp [collectExprVCs, hFind, hPre]

/-- First-class reference to ANY local function carrying a `decreases` measure
    is ALWAYS rejected by `collectExprVCs`. -/
theorem collectExprVCs_rejects_first_class_decreases_fn (fuel : Nat) (tm : TModule)
    (caller : TFn) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName : String) (f : TFn) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hFind : tm.functions.find? (fun g => g.name == fnName) = some f)
    (hDec : f.decreases.isSome = true) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller preconds env allBinders extraBinders pathHyps
        (.topRef fnName ts ty sp) = .error msg := by
  cases hPre : preconds.any (fun p => p.fnName == f.displayName) <;>
    simp [collectExprVCs, hFind, hPre, hDec]

/-- First-class reference to any external/imported function is ALWAYS rejected in Layer 1. -/
theorem collectExprVCs_rejects_imported_first_class_fn (fuel : Nat) (tm : TModule)
    (caller : TFn) (preconds : List FnPrecond) (env : List (String × HolTerm))
    (allBinders extraBinders : List (String × HolTy)) (pathHyps : List HolTerm)
    (fnName : String) (ts : List InferTy) (ty : InferTy) (sp : Span)
    (hNone : tm.functions.find? (fun g => g.name == fnName) = none) :
    ∃ msg,
      collectExprVCs (fuel + 1) tm caller preconds env allBinders extraBinders pathHyps
        (.topRef fnName ts ty sp) = .error msg := by
  simp [collectExprVCs, hNone]

/-! ### 3. Binder Shadowing & Well-Typedness of `HolTerm.inByte` -/

theorem dropShadowed_removes (names : List String) (env : List (String × HolTerm))
    (k : String) (v : HolTerm) (hMem : (k, v) ∈ dropShadowed names env) :
    k ∉ names := by
  simp [dropShadowed] at hMem
  exact hMem.2

theorem holTerm_inByte_well_typed (n : Nat) (t : HolTerm)
    (ht : holTermTy? n t = some .byte) :
    holTermTy? (n + 3) (HolTerm.inByte t) = some .bool := by
  cases n with
  | zero => simp [holTermTy?] at ht
  | succ n' =>
    have hConst : holTermTy? (n' + 1) (.const "Byte.toInt" (.arrow .byte .int)) = some (.arrow .byte .int) := rfl
    have hByte : holTermTy? (n' + 2) (HolTerm.byteToInt t) = some .int := by
      unfold HolTerm.byteToInt
      rw [holTermTy?, hConst, ht]
      rfl
    have hInt0 : holTermTy? (n' + 2) (.intLit 0) = some .int := rfl
    have hInt255 : holTermTy? (n' + 2) (.intLit 255) = some .int := rfl
    have hLe1 : holTermTy? (n' + 3) (.le (.intLit 0) (HolTerm.byteToInt t)) = some .bool := by
      rw [holTermTy?, hInt0, hByte]
    have hLe2 : holTermTy? (n' + 3) (.le (HolTerm.byteToInt t) (.intLit 255)) = some .bool := by
      rw [holTermTy?, hByte, hInt255]
    unfold HolTerm.inByte
    rw [holTermTy?, hLe1, hLe2]

/-! ### 4. Closedness of Exported Definitions & Proof Obligations -/

/-- Every successfully exported `HolFnDef` has zero unbound free variables outside its
    parameter list (directly rules out `HOL-0-6`-style free-variable leaks). -/
theorem exportFnDef_body_closed (tm : TModule) (f : TFn) (d : HolFnDef)
    (hOk : exportFnDef tm f = .ok d) :
    ∃ fvs, freeVarNamesChecked 512 d.body = .ok fvs ∧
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
          · rename_i _ _ _ _ _ _ _ _ _ _ fvs hFvs
            split at hOk
            · simp at hOk
            · rename_i hFind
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

/-- Every proof obligation emitted by `exportModuleToHol` is completely closed
    (zero unbound free variables in `vc.goal`). -/
theorem exportModuleToHol_obligations_closed (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hOk : exportModuleToHol tm preconds = .ok exp) :
    ∀ vc ∈ exp.obligations, freeVarNamesChecked 512 vc.goal = .ok [] := by
  unfold exportModuleToHol at hOk
  simp only [bind, Except.bind] at hOk
  split at hOk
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
          · rename_i _ _ _ _ _ _ _ _ obls hObls
            simp only [Except.ok.injEq] at hOk
            subst hOk
            refine foldlM_except_all _ (fun vc => freeVarNamesChecked 512 vc.goal = .ok [])
              ?_ tm.functions [] obls (by intro _ h; cases h) hObls
            intro acc f acc' hAcc hStep
            split at hStep
            · cases hStep
            · rename_i st hSt
              rcases st with ⟨hParams, initExtra, initEnv, paramHyps, _⟩
              cases hFind : preconds.find? (fun p => p.fnName == f.displayName)
              · simp only [hFind] at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · rename_i _ _ _ numbered hNum
                    simp only [Except.ok.injEq] at hStep
                    subst hStep
                    have hNumClosed :
                        ∀ vc ∈ numbered, freeVarNamesChecked 512 vc.goal = .ok [] := by
                      refine mapM_except_all _ (fun vc => freeVarNamesChecked 512 vc.goal = .ok [])
                        ?_ _ numbered hNum
                      intro pair vc hItem
                      try simp only [bind, Except.bind] at hItem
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
              · rename_i pc
                simp only [hFind] at hStep
                split at hStep
                · cases hStep
                · split at hStep
                  · cases hStep
                  · split at hStep
                    · cases hStep
                    · rename_i _ _ _ _ numbered hNum
                      simp only [Except.ok.injEq] at hStep
                      subst hStep
                      have hNumClosed :
                          ∀ vc ∈ numbered, freeVarNamesChecked 512 vc.goal = .ok [] := by
                        refine mapM_except_all _ (fun vc => freeVarNamesChecked 512 vc.goal = .ok [])
                          ?_ _ numbered hNum
                        intro pair vc hItem
                        try simp only [bind, Except.bind] at hItem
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

/-- Layer 2 (`pure`) modules export with zero mandatory obligations. -/
theorem exportModuleToHol_non_core_no_obligations (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hLayer : tm.layer ≠ .core)
    (hOk : exportModuleToHol tm preconds = .ok exp) :
    exp.obligations = [] := by
  unfold exportModuleToHol at hOk
  have hNe : (tm.layer != .core) = true := by
    cases h : tm.layer
    · exact absurd h hLayer
    · rfl
    · rfl
    · rfl
  simp only [hNe, ↓reduceIte, bind, Except.bind] at hOk
  split at hOk
  · simp at hOk
  · split at hOk
    · simp at hOk
    · split at hOk
      · simp at hOk
      · simp only [Except.ok.injEq] at hOk
        subst hOk
        rfl

/-! ### 5. Semantic Soundness of `BuiltinOp.canTrap` Against `Eval.lean` -/

/-- Map every pure unary `BuiltinOp` to its `CoreUnOp` (mirroring `Lower.lean`). -/
def builtinToCoreUnOp? : BuiltinOp -> Option CoreUnOp
  | .floatNeg => some .floatNeg
  | .floatAbs => some .floatAbs
  | .floatSqrt => some .floatSqrt
  | .floatFromInt => some .floatFromInt
  | .byteFromInt => some .byteFromInt
  | .byteToInt => some .byteToInt
  | .charFromInt => some .charFromInt
  | .charToInt => some .charToInt
  | .stringLength => some .stringLength
  | .stringFromInt => some .stringFromInt
  | .stringFromUtf8 => some .stringFromUtf8
  | .arrayLength => some .arrayLength
  | .arenaNew => some .arenaNew
  | .arenaLen => some .arenaLen
  | _ => none

/-- Map every pure binary `BuiltinOp` to its `CoreBinOp` (mirroring `Lower.lean`). -/
def builtinToCoreBinOp? : BuiltinOp -> Option CoreBinOp
  | .floatAdd => some .floatAdd
  | .floatSub => some .floatSub
  | .floatMul => some .floatMul
  | .floatDiv => some .floatDiv
  | .floatLt => some .floatLt
  | .floatLe => some .floatLe
  | .floatGt => some .floatGt
  | .floatGe => some .floatGe
  | .floatCompare => some .floatCompare
  | .byteAdd => some .byteAdd
  | .byteSub => some .byteSub
  | .byteCompare => some .byteCompare
  | .charCompare => some .charCompare
  | .intQuot => some .intQuot
  | .intRem => some .intRem
  | .intCompare => some .intCompare
  | .boolCompare => some .boolCompare
  | .unitCompare => some .unitCompare
  | .stringAppend => some .stringAppend
  | .stringCompare => some .stringCompare
  | .stringByteAt => some .stringByteAt
  | .arrayGet => some .arrayGet
  | .arrayPush => some .arrayPush
  | .arrayAppend => some .arrayAppend
  | .arenaAlloc => some .arenaAlloc
  | .arenaGet => some .arenaGet
  | _ => none

/-- Exhaustive semantic soundness of `BuiltinOp.canTrap` for unary builtins:
    if `op.canTrap = false`, its lowered `CoreUnOp` NEVER returns `.trap` in `evalUnary`
    for ANY runtime value! -/
theorem builtinOp_canTrap_sound_unary (op : BuiltinOp) (uop : CoreUnOp)
    (hMap : builtinToCoreUnOp? op = some uop) (hNoTrap : op.canTrap = false)
    (v : Val) (resTy : Ty) (tr : TrapReason) :
    evalUnary uop v resTy ≠ .trap tr := by
  cases op <;> simp [builtinToCoreUnOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals
    cases v <;> simp [evalUnary]
  all_goals
    (intro hEq; split at hEq <;> (first | cases hEq | (split at hEq <;> cases hEq)))

/-- Exhaustive semantic soundness of `BuiltinOp.canTrap` for binary builtins:
    if `op.canTrap = false`, its lowered `CoreBinOp` NEVER returns `.trap` in `evalBinary`
    for ANY runtime values! -/
theorem builtinOp_canTrap_sound_binary (op : BuiltinOp) (bop : CoreBinOp)
    (hMap : builtinToCoreBinOp? op = some bop) (hNoTrap : op.canTrap = false)
    (v1 v2 : Val) (tr : TrapReason) :
    evalBinary bop v1 v2 ≠ .trap tr := by
  cases op <;> simp [builtinToCoreBinOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals
    cases v1 <;> cases v2 <;> simp [evalBinary]

end Xylem.Proofs.Core.HolExport
