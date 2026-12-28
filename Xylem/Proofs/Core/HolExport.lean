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
          · rename_i _ _ _ _ _ _ _ _ _ _ fvs hFvs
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

/-- Every proof obligation emitted by `exportModuleToHol` is completely closed
    (zero unbound free variables in `vc.goal`). -/
theorem exportModuleToHol_obligations_closed (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hOk : exportModuleToHol tm preconds = .ok exp) :
    ∀ vc ∈ exp.obligations, freeVarNamesChecked 1024 vc.goal = .ok [] := by
  unfold exportModuleToHol exportModuleToHolWithOpts at hOk
  simp only [bind, Except.bind] at hOk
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

/-- Layer 2 (`format`) modules export with zero mandatory obligations. -/
theorem exportModuleToHol_non_core_no_obligations (tm : TModule) (preconds : List FnPrecond)
    (exp : HolModuleExport) (hLayer : tm.layer ≠ .core)
    (hOk : exportModuleToHol tm preconds = .ok exp) :
    exp.obligations = [] := by
  unfold exportModuleToHol exportModuleToHolWithOpts at hOk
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
  | .assertCond => some .assertCond
  | .intBitNot w => some (.intBitNot w)
  | .intCountOnes w => some (.intCountOnes w)
  | .intLeadingZeros w => some (.intLeadingZeros w)
  | .intTrailingZeros w => some (.intTrailingZeros w)
  | .int32FromInt => some .int32FromInt
  | .int32ToInt => some .int32ToInt
  | .uint32FromInt => some .uint32FromInt
  | .uint32ToInt => some .uint32ToInt
  | .uint64FromInt => some .uint64FromInt
  | .uint64ToInt => some .uint64ToInt
  | .uint64WrapFromInt => some .uint64WrapFromInt
  | .uint64WrapToInt => some .uint64WrapToInt
  | .floatNeg => some .floatNeg
  | .floatAbs => some .floatAbs
  | .floatSqrt => some .floatSqrt
  | .floatFromInt => some .floatFromInt
  | .floatToFloat32 => some .floatToFloat32
  | .floatToInt => some .floatToInt
  | .float32Neg => some .float32Neg
  | .float32Abs => some .float32Abs
  | .float32Sqrt => some .float32Sqrt
  | .float32FromInt => some .float32FromInt
  | .float32FromFloat => some .floatToFloat32
  | .float32ToFloat => some .float32ToFloat
  | .float32ToInt => some .float32ToInt
  | .floatMathUn isF32 mop => some (.floatMathUn isF32 mop)
  | .vecLength dim => some (.vecLength dim)
  | .byteFromInt => some .byteFromInt
  | .byteToInt => some .byteToInt
  | .charFromInt => some .charFromInt
  | .charToInt => some .charToInt
  | .stringLength => some .stringLength
  | .stringFromInt => some .stringFromInt
  | .stringFromFloat => some .stringFromFloat
  | .floatParse => some .floatParse
  | .stringFromUtf8 => some .stringFromUtf8
  | .arrayLength => some .arrayLength
  | .boxNew => some .boxNew
  | .boxUnbox => some .boxUnbox
  | .boxGet => some .boxGet
  | .arenaNew => some .arenaNew
  | .arenaLen => some .arenaLen
  | .slotMapNew => some .slotMapNew
  | .slotMapLen => some .slotMapLen
  | .compactSlotMapNew => some .compactSlotMapNew
  | .compactSlotMapLen => some .compactSlotMapLen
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
  | .floatAdd => some .floatAdd
  | .floatSub => some .floatSub
  | .floatMul => some .floatMul
  | .floatDiv => some .floatDiv
  | .floatLt => some .floatLt
  | .floatLe => some .floatLe
  | .floatGt => some .floatGt
  | .floatGe => some .floatGe
  | .floatCompare => some .floatCompare
  | .float32Add => some .float32Add
  | .float32Sub => some .float32Sub
  | .float32Mul => some .float32Mul
  | .float32Div => some .float32Div
  | .float32Lt => some .float32Lt
  | .float32Le => some .float32Le
  | .float32Gt => some .float32Gt
  | .float32Ge => some .float32Ge
  | .float32Compare => some .float32Compare
  | .floatMathBin isF32 mop => some (.floatMathBin isF32 mop)
  | .vecScale dim => some (.vecScale dim)
  | .vecDot dim => some (.vecDot dim)
  | .vec3Cross => some .vec3Cross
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
  | .arenaIdCompare => some .arenaIdCompare
  | .slotIdCompare => some .slotIdCompare
  | .compactSlotIdCompare => some .compactSlotIdCompare
  | .gcIdCompare => some .gcIdCompare
  | _ => none

/-- Machine 64-bit container-length bound matching `runtime/xylem_rt.c:151,453`:
    - `String`: `utf8ByteSize < i64Max.toNat` (`≤ INT64_MAX - 1`, leaving room for the C NUL terminator),
    - `Array` / `Arena`: `length ≤ i64Max.toNat`,
    - All scalar and structured values satisfy this unconditionally (`True`). -/
def ValFitsI64Len : Val -> Prop
  | .string s => s.utf8ByteSize < i64Max.toNat
  | .array es => es.length ≤ i64Max.toNat
  | .arena _ es => es.length ≤ i64Max.toNat
  | .gcArena _ es => es.length ≤ i64Max.toNat
  | .slotMap _ slots _ liveLen => slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat
  | .compactSlotMap _ slots _ liveLen => slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat
  | .secondaryMap _ slots liveLen => slots.length ≤ i64Max.toNat ∧ liveLen ≤ i64Max.toNat
  | _ => True

/-- **Non-Vacuity Witness (`REG-S1A-4`):** Proves `ValFitsI64Len` is inhabited by realistic
    strings, arrays, arenas, and scalars. -/
theorem valFitsI64Len_non_vacuity_witness :
    ValFitsI64Len (.string "hello") ∧
    ValFitsI64Len (.array [.int 1, .int 2]) ∧
    ValFitsI64Len (.arena 1 [.string "node"]) ∧
    ValFitsI64Len (.int 42) := by
  refine ⟨by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
          by unfold ValFitsI64Len; decide,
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

/-- Exhaustive semantic soundness of `BuiltinOp.canTrap` for unary builtins:
    if `op.canTrap = false`, its lowered `CoreUnOp` NEVER returns `.trap` in `evalUnary`
    for ANY 64-bit-bounded runtime value (`ValFitsI64Len v`)! -/
theorem builtinOp_canTrap_sound_unary (op : BuiltinOp) (uop : CoreUnOp)
    (hMap : builtinToCoreUnOp? op = some uop) (hNoTrap : op.canTrap = false)
    (v : Val) (hFit : ValFitsI64Len v) (resTy : Ty) (tr : TrapReason) :
    evalUnary uop v resTy ≠ .trap tr := by
  cases op <;> simp [builtinToCoreUnOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals try (rename_i w; cases w)
  all_goals cases v <;> simp [evalUnary]
  all_goals try (intro hEq; split at hEq <;> cases hEq)
  all_goals try (intro hEq; split at hEq <;> (try split at hEq) <;> cases hEq)
  · rename_i s
    have hOk := checkedI64_ofNat_ok_of_le s.utf8ByteSize (Nat.le_of_lt hFit)
    simp [liftIntResult, hOk]
  · rename_i elems
    cases hTB : evalUnary.toBytes elems with
    | none => simp
    | some bs =>
      simp only
      cases hDec : decodeUtf8Strict bs with
      | ok _ => simp
      | error badIdx =>
        have hLe : badIdx ≤ i64Max.toNat := by
          have h1 := decodeUtf8Strict_error_le bs badIdx hDec
          have h2 := toBytes_length_eq elems bs hTB
          exact Nat.le_trans h1 (h2 ▸ hFit)
        have hOk := checkedI64_ofNat_ok_of_le badIdx hLe
        simp [hOk]
  · rename_i elems
    have hOk := checkedI64_ofNat_ok_of_le elems.length hFit
    simp [liftIntResult, hOk]
  · rename_i elems
    have hOk := checkedI64_ofNat_ok_of_le elems.length hFit
    simp [liftIntResult, hOk]
  · rename_i liveLen
    have hOk := checkedI64_ofNat_ok_of_le liveLen hFit.2
    simp [liftIntResult, hOk]
  · rename_i liveLen
    have hOk := checkedI64_ofNat_ok_of_le liveLen hFit.2
    simp [liftIntResult, hOk]

/-- Exhaustive semantic soundness of `BuiltinOp.canTrap` for binary builtins:
    if `op.canTrap = false`, its lowered `CoreBinOp` NEVER returns `.trap` in `evalBinary`
    for ANY 64-bit-bounded runtime values (`ValFitsI64Len v1`) with spare 32-bit arena capacity
    (`es.length ≤ u32Max` on `.arenaAlloc`, matching Stage 5 packed 32/32 `ArenaId` in `runtime/xylem_rt.c`)! -/
theorem builtinOp_canTrap_sound_binary (op : BuiltinOp) (bop : CoreBinOp)
    (hMap : builtinToCoreBinOp? op = some bop) (hNoTrap : op.canTrap = false)
    (v1 v2 : Val) (hFit1 : ValFitsI64Len v1)
    (hCap : op = .arenaAlloc -> ∀ uid es, v1 = .arena uid es -> es.length ≤ u32Max)
    (tr : TrapReason) :
    evalBinary bop v1 v2 ≠ .trap tr := by
  cases op <;> simp [builtinToCoreBinOp?, BuiltinOp.canTrap] at hMap hNoTrap
  all_goals subst hMap
  all_goals try (rename_i w; cases w)
  all_goals
    unfold evalBinary
    dsimp only
    split <;> try simp
  · rename_i uid elems
    have hLe := hCap rfl uid elems rfl
    have hNotGt : ¬ (elems.length > u32Max) := Nat.not_lt.mpr hLe
    have hU32LtI64 : u32Max < i64Max.toNat := by decide
    have hOk := checkedI64_ofNat_ok_of_le elems.length (Nat.le_trans hLe (Nat.le_of_lt hU32LtI64))
    simp [hNotGt, hOk]

end Xylem.Proofs.Core.HolExport
