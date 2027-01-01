import Xylem.Core.Parser

namespace Xylem.Core

/-!
Extrinsic Lean 4 Soundness Proofs for the Xylem Recursive-Descent & Precedence-Climbing Parser
(`Xylem/Core/Parser.lean`):
- **`PState` Combinators (`expectTok`, `skipSemis`, `findMatchingRParen`):**
  exact advancement, token-buffer preservation, monotonicity, and matching-paren soundness.
- **Fixed-Width Numeric Literal & Pattern Bounds (`checkFixedIntExpr`, `checkFixedIntPat`, negation):**
  every accepted literal/pattern value lies within its exact signed/unsigned bit-width range
  (`i64`, `i32`, `u32`, `u64`, `u8`), out-of-range values and negated unsigned literals are rejected.
- **Operator Precedence & Non-Associativity (`binOpInfo?`, `parseBinLoop`):**
  strict precedence hierarchy (`|| < && < cmp < |> < +,- < *,/,%`), exact characterization of
  non-associative comparison operators, and chained-comparison rejection.
- **Data-First Pipe Desugaring (`desugarPipe`):**
  `x |> not` -> `unary .not x`, and for arbitrary arity `x |> f a1 ... an`, the flattened
  application spine is `(f, x :: [a1, ..., an])`.
- **Linear Token-Threading & Let-Item Scanners:**
  `parseBangVar` rejects ignored `_`-prefixed vars, `addThreadedVar` rejects duplicates and
  preserves `Nodup`, `buildThreadedPat` puts threaded vars first in exact order, and top-level
  `=` / `!` scanners stop cleanly at block boundaries.
- **Constraint, Deriving, Explicit-Export, & Module/EOF Discipline:**
  builtin `{Eq, Ord, Hash}` constraint uniqueness & `Nodup`, wildcard `exposing (..)` rejection,
  unknown deriving rejection, misplaced `!/try/defer/errdefer` rejection, `parseDecls` EOF
  termination (no silently dropped trailing tokens), layer-keyword requirement, and fuel-0
  fail-closed guarantees across all recursive-descent entry points.
-/

/-! ### 1. `PState` Combinators & Matching-Paren Soundness -/

theorem expectTok_ok_spec (k : TokKind) (st : PState) (tok : Token) (st' : PState)
    (h : expectTok k st = .ok (tok, st')) :
    tok = st.peek ∧ (tok.kind == k) = true ∧ st'.pos = st.pos + 1 ∧ st'.tokens = st.tokens := by
  unfold expectTok at h
  dsimp only at h
  split at h
  · rename_i hEq
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hEq, rfl, rfl⟩
  · cases h

theorem expectTok_mismatch_fails (k : TokKind) (st : PState) (h : (st.peek.kind == k) = false) :
    ∃ err, expectTok k st = .error err := by
  unfold expectTok
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem skipSemis_monotone (fuel : Nat) (st : PState) :
    st.pos ≤ (skipSemis fuel st).pos ∧ (skipSemis fuel st).tokens = st.tokens := by
  induction fuel generalizing st with
  | zero => exact ⟨Nat.le_refl _, rfl⟩
  | succ fuel' ih =>
    unfold skipSemis
    split
    · have ⟨hP, hT⟩ := ih { st with pos := st.pos + 1 }
      exact ⟨by dsimp only at hP; omega, hT⟩
    · exact ⟨Nat.le_refl _, rfl⟩

theorem skipSemis_non_semi_id (fuel : Nat) (st : PState)
    (h : (st.peek.kind == TokKind.vSemi) = false) :
    skipSemis fuel st = st := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    unfold skipSemis
    simp [h]

theorem findMatchingRParen_fuel_zero_none (st : PState) (delta depth : Nat) :
    findMatchingRParen 0 st delta depth = none := rfl

theorem findMatchingRParen_sound (fuel : Nat) (st : PState) (delta depth endDelta : Nat)
    (h : findMatchingRParen fuel st delta depth = some endDelta) :
    delta ≤ endDelta ∧ (st.peekAt endDelta).kind = .rParen := by
  induction fuel generalizing delta depth with
  | zero => cases h
  | succ fuel' ih =>
    unfold findMatchingRParen at h
    dsimp only at h
    cases hK : (st.peekAt delta).kind
    all_goals
      simp only [hK] at h
      first
      | cases h
      | (split at h
         · simp only [Option.some.injEq] at h
           subst h
           exact ⟨Nat.le_refl _, hK⟩
         · have ⟨hLe, hRP⟩ := ih (delta + 1) (depth - 1) h
           exact ⟨by omega, hRP⟩)
      | (have ⟨hLe, hRP⟩ := ih (delta + 1) _ h
         exact ⟨by omega, hRP⟩)

/-! ### 2. Fixed-Width Numeric Literal & Pattern Range Soundness -/

theorem checkFixedIntExpr_ok_in_range (n : Nat) (w : IntWidth) (sp : Span) (e : Expr)
    (h : checkFixedIntExpr n w sp = .ok e) :
    match w with
    | .i64 => e = .intLit (Int.ofNat n) sp ∧ inI64Range (Int.ofNat n) = true
    | .i32 => e = .int32Lit (Int.ofNat n) sp ∧ inI32Range (Int.ofNat n) = true
    | .u32 => e = .uint32Lit n sp ∧ n ≤ u32Max
    | .u64 => e = .uint64Lit n sp ∧ n ≤ u64Max
    | .u8 => e = .byteLit n sp ∧ n ≤ 255 := by
  cases w
  all_goals
    unfold checkFixedIntExpr at h
    dsimp only at h ⊢
    split at h
    · rename_i hLe
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      first
      | exact hLe
      | (have hNN : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
         unfold inI64Range i64Min i64Max
         unfold i64Max at hLe
         simp only [decide_eq_true_eq]
         omega)
      | (have hNN : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
         unfold inI32Range i32Min i32Max
         unfold i32Max at hLe
         simp only [decide_eq_true_eq]
         omega)
    · cases h

theorem checkFixedIntExpr_rejects_oob (n : Nat) (w : IntWidth) (sp : Span) :
    (match w with
     | .i64 => i64Max < Int.ofNat n
     | .i32 => i32Max < Int.ofNat n
     | .u32 => u32Max < n
     | .u64 => u64Max < n
     | .u8 => 255 < n) ->
    ∃ err, checkFixedIntExpr n w sp = .error err := by
  intro hGt
  cases w
  all_goals
    unfold checkFixedIntExpr
    dsimp only at hGt ⊢
    split
    · omega
    · exact ⟨_, rfl⟩

theorem checkFixedIntPat_ok_in_range (n : Nat) (w : IntWidth) (sp : Span) (p : Pat)
    (h : checkFixedIntPat n w sp = .ok p) :
    match w with
    | .i64 => p = .intLit (Int.ofNat n) sp ∧ inI64Range (Int.ofNat n) = true
    | .i32 => p = .fixedIntLit .i32 (Int.ofNat n) sp ∧ inI32Range (Int.ofNat n) = true
    | .u32 => p = .fixedIntLit .u32 (Int.ofNat n) sp ∧ n ≤ u32Max
    | .u64 => p = .fixedIntLit .u64 (Int.ofNat n) sp ∧ n ≤ u64Max
    | .u8 => p = .fixedIntLit .u8 (Int.ofNat n) sp ∧ n ≤ 255 := by
  cases w
  all_goals
    unfold checkFixedIntPat at h
    dsimp only at h ⊢
    split at h
    · rename_i hLe
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      first
      | exact hLe
      | (have hNN : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
         unfold inI64Range i64Min i64Max
         unfold i64Max at hLe
         simp only [decide_eq_true_eq]
         omega)
      | (have hNN : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
         unfold inI32Range i32Min i32Max
         unfold i32Max at hLe
         simp only [decide_eq_true_eq]
         omega)
    · cases h

theorem checkFixedIntPat_rejects_oob (n : Nat) (w : IntWidth) (sp : Span) :
    (match w with
     | .i64 => i64Max < Int.ofNat n
     | .i32 => i32Max < Int.ofNat n
     | .u32 => u32Max < n
     | .u64 => u64Max < n
     | .u8 => 255 < n) ->
    ∃ err, checkFixedIntPat n w sp = .error err := by
  intro hGt
  cases w
  all_goals
    unfold checkFixedIntPat
    dsimp only at hGt ⊢
    split
    · omega
    · exact ⟨_, rfl⟩

theorem parseUnary_rejects_neg_unsigned (fuel : Nat) (st : PState) (n : Nat) (w : IntWidth)
    (hUnsigned : w = .u32 ∨ w = .u64 ∨ w = .u8)
    (hMinus : st.peek.kind = .minus)
    (hNext : ({ st with pos := st.pos + 1 } : PState).peek.kind = .fixedIntLit n w) :
    ∃ err, parseUnary (fuel + 1) st = .error err := by
  unfold parseUnary
  dsimp only
  rw [hMinus]
  dsimp only
  rw [hNext]
  rcases hUnsigned with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem parsePatAtom_rejects_neg_unsigned (fuel : Nat) (st : PState) (n : Nat) (w : IntWidth)
    (hUnsigned : w = .u32 ∨ w = .u64 ∨ w = .u8)
    (hMinus : st.peek.kind = .minus)
    (hNext : ({ st with pos := st.pos + 1 } : PState).peek.kind = .fixedIntLit n w) :
    ∃ err, parsePatAtom (fuel + 1) st = .error err := by
  unfold parsePatAtom
  dsimp only
  rw [hMinus]
  dsimp only
  rw [hNext]
  rcases hUnsigned with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem parseUnary_accepts_i64Min (fuel : Nat) (st : PState)
    (hMinus : st.peek.kind = .minus)
    (hNext : ({ st with pos := st.pos + 1 } : PState).peek.kind = .intLit 9223372036854775808) :
    ∃ sp st', parseUnary (fuel + 1) st = .ok (.intLit i64Min sp, st') := by
  unfold parseUnary
  dsimp only
  rw [hMinus]
  dsimp only
  rw [hNext]
  have hIn : inI64Range (-(Int.ofNat 9223372036854775808)) = true := by decide
  simp only [hIn, ↓reduceIte]
  exact ⟨_, _, rfl⟩

theorem parseUnary_rejects_below_i64Min (fuel : Nat) (st : PState) (n : Nat)
    (hGt : 9223372036854775808 < n)
    (hMinus : st.peek.kind = .minus)
    (hNext : ({ st with pos := st.pos + 1 } : PState).peek.kind = .intLit n) :
    ∃ err, parseUnary (fuel + 1) st = .error err := by
  unfold parseUnary
  dsimp only
  rw [hMinus]
  dsimp only
  rw [hNext]
  have hOut : inI64Range (-(Int.ofNat n)) = false := by
    unfold inI64Range i64Min i64Max
    simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    omega
  simp only [hOut, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ### 3. Operator Precedence, Associativity, & Non-Associative Comparisons -/

theorem binOpInfo?_prec_bounds (k : TokKind) (prec : Nat) (isRight isNonAssoc : Bool) (op : BinOp)
    (h : binOpInfo? k = some (prec, isRight, isNonAssoc, op)) :
    1 ≤ prec ∧ prec ≤ 6 := by
  cases k <;> unfold binOpInfo? at h
  all_goals
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       rcases h with ⟨rfl, _, _, _⟩
       omega)
    | cases h

theorem binOpInfo?_prec_hierarchy :
    (binOpInfo? .pipePipe).map Prod.fst = some 1 ∧
    (binOpInfo? .ampAmp).map Prod.fst = some 2 ∧
    (binOpInfo? .eqEq).map Prod.fst = some 3 ∧
    (binOpInfo? .bangEq).map Prod.fst = some 3 ∧
    (binOpInfo? .lt).map Prod.fst = some 3 ∧
    (binOpInfo? .ltEq).map Prod.fst = some 3 ∧
    (binOpInfo? .gt).map Prod.fst = some 3 ∧
    (binOpInfo? .gtEq).map Prod.fst = some 3 ∧
    (binOpInfo? .pipeGt).map Prod.fst = some 4 ∧
    (binOpInfo? .plus).map Prod.fst = some 5 ∧
    (binOpInfo? .minus).map Prod.fst = some 5 ∧
    (binOpInfo? .star).map Prod.fst = some 6 ∧
    (binOpInfo? .slash).map Prod.fst = some 6 ∧
    (binOpInfo? .percent).map Prod.fst = some 6 := by
  decide

theorem binOpInfo?_nonAssoc_iff (k : TokKind) (prec : Nat) (isRight isNonAssoc : Bool) (op : BinOp)
    (h : binOpInfo? k = some (prec, isRight, isNonAssoc, op)) :
    (isNonAssoc = true ↔
      k = .eqEq ∨ k = .bangEq ∨ k = .lt ∨ k = .ltEq ∨ k = .gt ∨ k = .gtEq) ∧
    (isNonAssoc = true -> prec = 3 ∧ isRight = false) := by
  cases k <;> unfold binOpInfo? at h
  all_goals
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       rcases h with ⟨rfl, rfl, rfl, rfl⟩
       simp)
    | cases h

theorem parseBinLoop_rejects_chained_comparison (fuel : Nat) (lhs : Expr) (st : PState)
    (hCmp : st.peek.kind = .eqEq ∨ st.peek.kind = .bangEq ∨ st.peek.kind = .lt ∨
            st.peek.kind = .ltEq ∨ st.peek.kind = .gt ∨ st.peek.kind = .gtEq) :
    ∃ err, parseBinLoop (fuel + 1) 3 true lhs st = .error err := by
  unfold parseBinLoop
  rcases hCmp with h | h | h | h | h | h <;> (rw [h]; exact ⟨_, rfl⟩)

/-! ### 4. Data-First Pipe Desugaring (`desugarPipe`) -/

/-- Flatten a left-nested application spine `((f a1) a2) ... an` into `(f, [a1, a2, ..., an])`. -/
def appSpine : Expr -> Expr × List Expr
  | .app f a _ =>
    let (h, args) := appSpine f
    (h, args ++ [a])
  | other => (other, [])

private theorem collectApp_eq_appSpine : ∀ (e : Expr) (acc : List Expr),
    desugarPipe.collectApp e acc = ((appSpine e).1, (appSpine e).2 ++ acc)
  | .app f a _, acc => by
    have ih := collectApp_eq_appSpine f (a :: acc)
    simp only [desugarPipe.collectApp, appSpine, ih, List.append_assoc, List.singleton_append]
  | .intLit _ _, _ | .int32Lit _ _, _ | .uint32Lit _ _, _ | .uint64Lit _ _, _ | .byteLit _ _, _
  | .floatLit _ _, _ | .float32Lit _ _, _ | .boolLit _ _, _ | .charLit _ _, _ | .stringLit _ _, _
  | .unitLit _, _ | .var _ _, _ | .qualVar _ _ _, _ | .ctor _ _, _ | .qualCtor _ _ _, _
  | .hole _ _, _ | .tuple _ _, _ | .arrayLit _ _, _ | .recordLit _ _ _, _
  | .recordUpdate _ _ _, _ | .fieldAccess _ _ _, _ | .borrow _ _, _ | .copyExpr _ _, _
  | .unary _ _ _, _ | .binary _ _ _ _, _ | .lambda _ _ _, _ | .letIn _ _ _, _
  | .loopIn _ _ _ _ _, _ | .recur _ _, _
  | .caseOf _ _ _, _ | .caseGuards _ _, _ | .tryExpr _ _, _ => by
    simp [desugarPipe.collectApp, appSpine]

private theorem appSpine_head_not_app : ∀ (e : Expr) (g a : Expr) (s : Span),
    (appSpine e).1 ≠ .app g a s
  | .app f _ _, g, a, s => by
    simpa [appSpine] using appSpine_head_not_app f g a s
  | .intLit _ _, _, _, _ | .int32Lit _ _, _, _, _ | .uint32Lit _ _, _, _, _
  | .uint64Lit _ _, _, _, _ | .byteLit _ _, _, _, _ | .floatLit _ _, _, _, _
  | .float32Lit _ _, _, _, _ | .boolLit _ _, _, _, _ | .charLit _ _, _, _, _
  | .stringLit _ _, _, _, _ | .unitLit _, _, _, _ | .var _ _, _, _, _
  | .qualVar _ _ _, _, _, _ | .ctor _ _, _, _, _ | .qualCtor _ _ _, _, _, _
  | .hole _ _, _, _, _ | .tuple _ _, _, _, _ | .arrayLit _ _, _, _, _
  | .recordLit _ _ _, _, _, _ | .recordUpdate _ _ _, _, _, _ | .fieldAccess _ _ _, _, _, _
  | .borrow _ _, _, _, _ | .copyExpr _ _, _, _, _ | .unary _ _ _, _, _, _
  | .binary _ _ _ _, _, _, _ | .lambda _ _ _, _, _, _ | .letIn _ _ _, _, _, _
  | .loopIn _ _ _ _ _, _, _, _ | .recur _ _, _, _, _
  | .caseOf _ _ _, _, _, _ | .caseGuards _ _, _, _, _ | .tryExpr _ _, _, _, _ => fun h => by cases h

private theorem appSpine_foldl_app (head : Expr) (args : List Expr) :
    appSpine (args.foldl (fun acc arg => Expr.app acc arg (Span.merge acc.span arg.span)) head) =
    ((appSpine head).1, (appSpine head).2 ++ args) := by
  induction args generalizing head with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, appSpine, List.append_assoc, List.singleton_append]

theorem desugarPipe_not (lhs : Expr) (sp0 sp : Span) :
    desugarPipe lhs (.var "not" sp0) sp = .unary .not lhs sp := rfl

theorem desugarPipe_atom_non_not (lhs f : Expr) (sp : Span)
    (hNotApp : ∀ g a s, f ≠ .app g a s)
    (hNotNot : ∀ s, f ≠ .var "not" s) :
    desugarPipe lhs f sp = .app f lhs sp := by
  unfold desugarPipe
  have hCol : desugarPipe.collectApp f [] = (f, []) := by
    cases f with
    | app g a s => exact absurd rfl (hNotApp g a s)
    | _ => rfl
  rw [hCol]
  cases f with
  | var name s =>
    dsimp only
    split
    · rename_i hVarEq _
      injection hVarEq with hName hS
      subst hName; subst hS
      exact absurd rfl (hNotNot s)
    · rfl
    · rename_i hNotEmpty _; exact absurd rfl hNotEmpty
  | _ => rfl

/-- **Arbitrary-Arity Data-First Pipe Desugaring:**
    For any `rhs` whose flattened application spine is `(head, args)` (and not bare `not`),
    `desugarPipe lhs rhs sp` produces an application spine with the EXACT same head and `lhs`
    inserted as the first argument ahead of `args`: `(head, lhs :: args)`. -/
theorem desugarPipe_data_first_spine (lhs rhs : Expr) (sp : Span)
    (hNotBareNot : ∀ s, appSpine rhs ≠ (.var "not" s, [])) :
    appSpine (desugarPipe lhs rhs sp) = ((appSpine rhs).1, lhs :: (appSpine rhs).2) := by
  unfold desugarPipe
  rw [collectApp_eq_appSpine rhs [], List.append_nil]
  have hHeadNotApp := appSpine_head_not_app rhs
  cases hSp : appSpine rhs with
  | mk head args =>
    dsimp only
    cases args with
    | nil =>
      cases head with
      | var name s =>
        split
        · rename_i hVarEq _
          injection hVarEq with hName hS
          subst hName; subst hS
          exact absurd hSp (hNotBareNot s)
        · simp [appSpine]
        · rename_i hNotEmpty _; exact absurd rfl hNotEmpty
      | app g a s =>
        rw [hSp] at hHeadNotApp
        exact absurd rfl (hHeadNotApp g a s)
      | _ => simp [appSpine]
    | cons a1 rest =>
      have hHeadSp : appSpine head = (head, []) := by
        cases head with
        | app g a s =>
          rw [hSp] at hHeadNotApp
          exact absurd rfl (hHeadNotApp g a s)
        | _ => rfl
      split
      · rename_i _ hEmpty; cases hEmpty
      · rename_i hEmpty; cases hEmpty
      · rw [appSpine_foldl_app]
        simp [appSpine, hHeadSp]

/-! ### 5. Token-Threading & Top-Level Let Scanners -/

theorem parseBangVar_rejects_ignored (st : PState) (name : String)
    (hIdent : ({ st with pos := st.pos + 1 } : PState).peek.kind = .lowerIdent name)
    (hUnder : name.startsWith "_" = true) :
    ∃ err, parseBangVar st = .error err := by
  unfold parseBangVar
  dsimp only
  rw [hIdent]
  simp only [hUnder, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem parseBangVar_rejects_non_ident (st : PState)
    (hNon : ∀ name, ({ st with pos := st.pos + 1 } : PState).peek.kind ≠ .lowerIdent name) :
    ∃ err, parseBangVar st = .error err := by
  unfold parseBangVar
  dsimp only
  cases hK : ({ st with pos := st.pos + 1 } : PState).peek.kind
  all_goals
    first
    | exact absurd hK (hNon _)
    | exact ⟨_, rfl⟩

theorem addThreadedVar_rejects_dup (toks : List (String × Span)) (tv : String × Span)
    (hMem : tv.1 ∈ toks.map Prod.fst) :
    ∃ err, addThreadedVar toks tv = .error err := by
  unfold addThreadedVar
  have hAny : toks.any (fun (n, _) => n == tv.1) = true := by
    rw [List.any_eq_true]
    rw [List.mem_map] at hMem
    rcases hMem with ⟨⟨n, sp⟩, hIn, hEq⟩
    dsimp only at hEq
    exact ⟨(n, sp), hIn, by simp [hEq]⟩
  simp only [hAny, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hNd : xs.Nodup) (hNotMem : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp [List.Nodup]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hNotMem
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, not_or] at hNd ⊢
    refine ⟨⟨hNd.1, fun hEq => hNotMem.1 hEq.symm⟩, ih hNd.2 hNotMem.2⟩

theorem addThreadedVar_preserves_nodup (toks : List (String × Span)) (tv : String × Span)
    (toks' : List (String × Span))
    (hNd : (toks.map Prod.fst).Nodup)
    (hOk : addThreadedVar toks tv = .ok toks') :
    (toks'.map Prod.fst).Nodup ∧ tv.1 ∈ toks'.map Prod.fst := by
  unfold addThreadedVar at hOk
  split at hOk
  · cases hOk
  · rename_i hNotAny
    simp only [Except.ok.injEq] at hOk
    subst hOk
    have hNotMem : tv.1 ∉ toks.map Prod.fst := by
      intro hMem
      rw [List.mem_map] at hMem
      rcases hMem with ⟨⟨n, sp⟩, hIn, hEq⟩
      dsimp only at hEq
      have hAny : toks.any (fun (m, _) => m == tv.1) = true :=
        List.any_eq_true.mpr ⟨(n, sp), hIn, by simp [hEq]⟩
      exact hNotAny hAny
    rw [List.map_append, List.map_singleton]
    exact ⟨nodup_append_singleton hNd hNotMem, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

theorem buildThreadedPat_rejects_empty (rhsSpan : Span) :
    ∃ err, buildThreadedPat none [] rhsSpan = .error err :=
  ⟨_, rfl⟩

theorem buildThreadedPat_normal_passthrough (p : Pat) (rhsSpan : Span) :
    buildThreadedPat (some p) [] rhsSpan = .ok p := rfl

theorem buildThreadedPat_single_bare (n : String) (sp rhsSpan : Span) :
    buildThreadedPat none [(n, sp)] rhsSpan = .ok (.var n sp) := rfl

theorem buildThreadedPat_threaded_vars_first (p : Pat) (t0 : String × Span)
    (rest : List (String × Span)) (rhsSpan : Span) :
    buildThreadedPat (some p) (t0 :: rest) rhsSpan =
    .ok (.tuple (((t0 :: rest).map fun (n, sp) => Pat.var n sp) ++ [p]) (Span.merge t0.2 p.span)) :=
  rfl

theorem hasTopLevelEqInLetItem_stops_at_boundary (st : PState) (tok : Token)
    (hAt : st.tokens[st.pos]? = some tok)
    (hBnd : tok.kind = .eof ∨ tok.kind = .vSemi ∨ tok.kind = .kwIn ∨
            tok.kind = .rParen ∨ tok.kind = .rBracket ∨ tok.kind = .rBrace ∨ tok.kind = .vClose) :
    hasTopLevelEqInLetItem st = false := by
  unfold hasTopLevelEqInLetItem
  unfold hasTopLevelEqInLetItem.go
  rw [hAt]
  rcases hBnd with h | h | h | h | h | h | h <;> simp [h]

theorem hasTopLevelEqInLetItem_true_at_eq (st : PState) (tok : Token)
    (hAt : st.tokens[st.pos]? = some tok) (hEq : tok.kind = .eq) :
    hasTopLevelEqInLetItem st = true := by
  unfold hasTopLevelEqInLetItem
  unfold hasTopLevelEqInLetItem.go
  rw [hAt]
  simp [hEq]

theorem hasTopLevelBangInLetItem_stops_at_boundary (st : PState) (tok : Token)
    (hAt : st.tokens[st.pos]? = some tok)
    (hBnd : tok.kind = .eof ∨ tok.kind = .vSemi ∨ tok.kind = .kwIn ∨
            tok.kind = .rParen ∨ tok.kind = .rBracket ∨ tok.kind = .rBrace ∨ tok.kind = .vClose) :
    hasTopLevelBangInLetItem st = false := by
  unfold hasTopLevelBangInLetItem
  unfold hasTopLevelBangInLetItem.go
  rw [hAt]
  rcases hBnd with h | h | h | h | h | h | h <;> simp [h]

theorem hasTopLevelBangInLetItem_true_at_bang (st : PState) (tok : Token)
    (hAt : st.tokens[st.pos]? = some tok) (hBang : tok.kind = .bang) :
    hasTopLevelBangInLetItem st = true := by
  unfold hasTopLevelBangInLetItem
  unfold hasTopLevelBangInLetItem.go
  rw [hAt]
  simp [hBang]

/-! ### 6. Constraints, Deriving, Explicit Exports, & Expression Syntax Discipline -/

theorem isBuiltinConstraintName_iff (s : String) :
    isBuiltinConstraintName s = true ↔ s = "Eq" ∨ s = "Ord" ∨ s = "Hash" := by
  unfold isBuiltinConstraintName
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem addParsedConstraint_rejects_unknown (sp : Span) (cname tv : String) (acc : ParsedConstraints)
    (hNot : isBuiltinConstraintName cname = false) :
    ∃ err, addParsedConstraint sp cname tv acc = .error err := by
  have hNe : cname ≠ "Eq" ∧ cname ≠ "Ord" ∧ cname ≠ "Hash" := by
    unfold isBuiltinConstraintName at hNot
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNot
    exact ⟨hNot.1.1, hNot.1.2, hNot.2⟩
  unfold addParsedConstraint
  split
  · exact absurd rfl hNe.1
  · exact absurd rfl hNe.2.1
  · exact absurd rfl hNe.2.2
  · exact ⟨_, rfl⟩

theorem addParsedConstraint_preserves_nodup (sp : Span) (cname tv : String)
    (acc acc' : ParsedConstraints)
    (hEq : acc.eqs.Nodup) (hOrd : acc.ords.Nodup) (hHash : acc.hashes.Nodup)
    (hOk : addParsedConstraint sp cname tv acc = .ok acc') :
    acc'.eqs.Nodup ∧ acc'.ords.Nodup ∧ acc'.hashes.Nodup := by
  unfold addParsedConstraint at hOk
  split at hOk
  · split at hOk
    · cases hOk
    · rename_i hNot
      simp only [Except.ok.injEq] at hOk
      subst hOk
      have hNM : tv ∉ acc.eqs := fun hm => hNot (by simp [hm])
      exact ⟨List.nodup_cons.mpr ⟨hNM, hEq⟩, hOrd, hHash⟩
  · split at hOk
    · cases hOk
    · rename_i hNot
      simp only [Except.ok.injEq] at hOk
      subst hOk
      have hNM : tv ∉ acc.ords := fun hm => hNot (by simp [hm])
      exact ⟨hEq, List.nodup_cons.mpr ⟨hNM, hOrd⟩, hHash⟩
  · split at hOk
    · cases hOk
    · rename_i hNot
      simp only [Except.ok.injEq] at hOk
      subst hOk
      have hNM : tv ∉ acc.hashes := fun hm => hNot (by simp [hm])
      exact ⟨hEq, hOrd, List.nodup_cons.mpr ⟨hNM, hHash⟩⟩
  · cases hOk

theorem addParsedConstraint_rejects_dup_eq (sp : Span) (tv : String) (acc : ParsedConstraints)
    (hMem : tv ∈ acc.eqs) :
    ∃ err, addParsedConstraint sp "Eq" tv acc = .error err := by
  unfold addParsedConstraint
  have hC : acc.eqs.contains tv = true := by simp [hMem]
  simp only [hC, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem parseParenConstraints_rejects_empty (fuel : Nat) (st : PState)
    (hRP : st.peek.kind = .rParen) :
    ∃ err, parseParenConstraints (fuel + 1) st {} = .error err := by
  unfold parseParenConstraints
  dsimp only
  rw [hRP]
  exact ⟨_, rfl⟩

theorem parseParenConstraints_rejects_trailing_comma (fuel : Nat) (st : PState)
    (acc : ParsedConstraints) (hRP : st.peek.kind = .rParen) :
    ∃ err, parseParenConstraints (fuel + 1) st acc = .error err := by
  unfold parseParenConstraints
  dsimp only
  rw [hRP]
  dsimp only
  split <;> exact ⟨_, rfl⟩

theorem parseExportList_rejects_wildcard (fuel : Nat) (st : PState) (acc : List ExportItem)
    (hDD : st.peek.kind = .dotDot) :
    ∃ err, parseExportList (fuel + 1) st acc = .error err := by
  unfold parseExportList
  dsimp only
  rw [hDD]
  exact ⟨_, rfl⟩

theorem parseDerivingItems_rejects_unknown (fuel : Nat) (st : PState) (acc : List DerivingItem)
    (other : String) (hTok : st.peek.kind = .upperIdent other)
    (hNe : other ≠ "Eq" ∧ other ≠ "Ord" ∧ other ≠ "Hash" ∧ other ≠ "Debug") :
    ∃ err, parseDerivingItems (fuel + 1) st acc = .error err := by
  unfold parseDerivingItems
  rw [hTok]
  split
  · rename_i h; injection h with hS; exact absurd hS hNe.1
  · rename_i h; injection h with hS; exact absurd hS hNe.2.1
  · rename_i h; injection h with hS; exact absurd hS hNe.2.2.1
  · rename_i h; injection h with hS; exact absurd hS hNe.2.2.2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem parseAtom_rejects_misplaced_stmt_keywords (fuel : Nat) (st : PState)
    (hK : st.peek.kind = .bang ∨ st.peek.kind = .kwTry ∨
          st.peek.kind = .kwDefer ∨ st.peek.kind = .kwErrdefer) :
    ∃ err, parseAtom (fuel + 1) st = .error err := by
  unfold parseAtom
  dsimp only
  rcases hK with h | h | h | h <;> (rw [h]; exact ⟨_, rfl⟩)

/-! ### 7. Top-Level Module, EOF Termination, & Fuel-0 Fail-Closed Guarantees -/

private theorem tokKind_beq_eof_eq (k : TokKind) (h : (k == TokKind.eof) = true) : k = .eof := by
  cases k <;> first | rfl | cases h

/-- Whenever `parseDecls` succeeds, the final parser position is guaranteed to sit at `.eof`
    (no trailing tokens are ever silently ignored). -/
theorem parseDecls_ends_at_eof (fuel : Nat) (st : PState) (acc : List Decl)
    (decls : List Decl) (stEnd : PState)
    (hOk : parseDecls fuel st acc = .ok (decls, stEnd)) :
    stEnd.peek.kind = .eof := by
  induction fuel generalizing st acc with
  | zero => cases hOk
  | succ fuel' ih =>
    unfold parseDecls at hOk
    dsimp only at hOk
    split at hOk
    · rename_i hEof
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨_, rfl⟩
      exact tokKind_beq_eof_eq _ hEof
    · cases hD : parseDecl fuel' (skipSemis fuel' st) with
      | error e => rw [hD] at hOk; cases hOk
      | ok res =>
        rw [hD] at hOk
        rcases res with ⟨d, st2⟩
        exact ih st2 (d :: acc) hOk

/-- `parseTokens` requires the first non-`vSemi` token after layout insertion to be one of the
    four Xylem layer keywords (`core`, `format`, `shell`, `ffi`). -/
theorem parseTokens_requires_layer_keyword (tokens : List Token)
    (hNotLayer :
      let laidOut := insertLayout tokens
      let arr := laidOut.toArray
      let st0 := skipSemis (arr.size * 6 + 64) { tokens := arr, pos := 0 }
      st0.peek.kind ≠ .kwCore ∧ st0.peek.kind ≠ .kwFormat ∧
      st0.peek.kind ≠ .kwShell ∧ st0.peek.kind ≠ .kwFfi) :
    ∃ err, parseTokens tokens = .error err := by
  unfold parseTokens
  simp only [bind, Except.bind]
  dsimp only at hNotLayer ⊢
  cases hK : (skipSemis ((insertLayout tokens).toArray.size * 6 + 64)
      { tokens := (insertLayout tokens).toArray, pos := 0 }).peek.kind
  all_goals
    first
    | exact absurd hK hNotLayer.1
    | exact absurd hK hNotLayer.2.1
    | exact absurd hK hNotLayer.2.2.1
    | exact absurd hK hNotLayer.2.2.2
    | exact ⟨_, rfl⟩

/-- Any lexer error is propagated verbatim (same `span` and `message`) by `parse`. -/
theorem parse_propagates_lex_error (source : String) (e : LexError)
    (hLex : lex source = .error e) :
    parse source = .error { span := e.span, message := e.message } := by
  unfold parse
  rw [hLex]

theorem parse_rejects_empty : ∃ err, parse "" = .error err := by
  have hLex : lex "" = .ok [Token.mk .eof (Span.point { offset := 0, line := 1, col := 1 })] := rfl
  unfold parse
  rw [hLex]
  exact parseTokens_requires_layer_keyword _
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

/-- Every fuel-bounded recursive-descent entry point fails closed at `fuel = 0`. -/
theorem parser_fuel_zero_fails (st : PState) (minPrec : Nat) (lhs : Expr) :
    (∃ e, parseTyAtom 0 st = .error e) ∧
    (∃ e, parseTyApp 0 st = .error e) ∧
    (∃ e, parseTyExpr 0 st = .error e) ∧
    (∃ e, parsePatAtom 0 st = .error e) ∧
    (∃ e, parsePat 0 st = .error e) ∧
    (∃ e, parseExpr 0 st = .error e) ∧
    (∃ e, parseBinExpr 0 minPrec st = .error e) ∧
    (∃ e, parseBinLoop 0 minPrec false lhs st = .error e) ∧
    (∃ e, parseUnary 0 st = .error e) ∧
    (∃ e, parseApp 0 st = .error e) ∧
    (∃ e, parsePostfix 0 st = .error e) ∧
    (∃ e, parseAtom 0 st = .error e) ∧
    (∃ e, parseModuleName 0 st [] = .error e) ∧
    (∃ e, parseExportList 0 st [] = .error e) ∧
    (∃ e, parseImports 0 st [] = .error e) ∧
    (∃ e, parseDerivingItems 0 st [] = .error e) ∧
    (∃ e, parseParenConstraints 0 st {} = .error e) ∧
    (∃ e, parseDecls 0 st [] = .error e) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
   ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
   ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end Xylem.Core
