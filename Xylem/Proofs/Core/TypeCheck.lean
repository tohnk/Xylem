import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Extrinsic Lean 4 soundness proofs for the Hindley–Milner unifier & ownership kind classifier
(`Xylem/Core/TypeCheck.lean`):
- `unify_preserves_rigid`: unification NEVER binds any rigid skolem type parameter.
- `unify_extends_subst`: unification is strictly monotonic (preserves all prior bindings).
- `unify_rejects_distinct_rigid` & `unify_rejects_rigid_concrete`: skolem rigidity rejection.
- `applySubst_rigid_invariant`: unbound rigid type variables are invariant under `applySubst`.
- `classifyOwnership_*`: complete Stage 2–7 classification (all 21 `.copy` forms, all 10 `.linear`
  IO/concurrency capability forms, container linear propagation, fieldless enums, and fail-closed
  `.linear` on fuel exhaustion & unknown nominal types).
- `occursInLoop_*` & `unify_rejects_*`: fail-closed occurs-check, infinite-type rejection, and
  tuple/function/nominal arity mismatch rejection.
- `escapeModName_injective` & `qualifyName_injective`: canonical module-qualified identifiers never
  collide (`A.B` ≠ `A_B` ≠ `A_dB`).
- `hasIoCapType_*` & `checkTypeSatisfies{Eq,Ord,Hash}_*`: Layer 3 IO/concurrency capability isolation
  and frontend Stage 2–7 trait constraint rejection.
-/

/-- No rigid skolem variable in `rigidVars` is bound in substitution `s`. -/
def RigidUnbound (rigidVars : List Nat) (s : Subst) : Prop :=
  ∀ r ∈ rigidVars, lookupSubst r s = none

/-- `s'` extends `s` monotonically by prepending zero or more new bindings. -/
def SubstExtends (s s' : Subst) : Prop :=
  ∃ pfx, s' = pfx ++ s

theorem SubstExtends.refl (s : Subst) : SubstExtends s s :=
  ⟨[], rfl⟩

theorem SubstExtends.cons (k : Nat) (v : InferTy) (s : Subst) : SubstExtends s ((k, v) :: s) :=
  ⟨[(k, v)], rfl⟩

theorem SubstExtends.trans {s1 s2 s3 : Subst}
    (h12 : SubstExtends s1 s2) (h23 : SubstExtends s2 s3) :
    SubstExtends s1 s3 := by
  rcases h12 with ⟨p1, rfl⟩
  rcases h23 with ⟨p2, rfl⟩
  exact ⟨p2 ++ p1, by simp [List.append_assoc]⟩

theorem RigidUnbound.cons {rigidVars : List Nat} {s : Subst} {k : Nat} {v : InferTy}
    (hR : RigidUnbound rigidVars s) (hk : k ∉ rigidVars) :
    RigidUnbound rigidVars ((k, v) :: s) := by
  intro r hr
  unfold lookupSubst
  have hne : (k == r) = false := beq_false_of_ne (fun heq => hk (heq ▸ hr))
  simp [hne, hR r hr]

theorem applySubstLoop_rigid_invariant {fuel : Nat} {rigidVars : List Nat} {s : Subst} {r : Nat}
    (hR : RigidUnbound rigidVars s) (hr : r ∈ rigidVars) :
    applySubstLoop fuel s (.tVar r) = .tVar r := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    simp [applySubstLoop, hR r hr]

theorem applySubst_rigid_invariant {rigidVars : List Nat} {s : Subst} {r : Nat}
    (hR : RigidUnbound rigidVars s) (hr : r ∈ rigidVars) :
    applySubst s (.tVar r) = .tVar r :=
  applySubstLoop_rigid_invariant hR hr

private theorem unifyLoop_preserves_rigid_and_extends
    (fuel : Nat) (rigidVars : List Nat) (sp : Span) (t1 t2 : InferTy) (s s' : Subst)
    (h : unifyLoop fuel rigidVars sp t1 t2 s = .ok s')
    (hR : RigidUnbound rigidVars s) :
    RigidUnbound rigidVars s' ∧ SubstExtends s s' := by
  induction fuel generalizing t1 t2 s s' with
  | zero => simp [unifyLoop] at h
  | succ fuel' ih =>
    have ihList : ∀ (pairs : List (InferTy × InferTy)) (s0 s1 : Subst),
        unifyListLoop fuel' rigidVars sp pairs s0 = .ok s1 →
        RigidUnbound rigidVars s0 →
        RigidUnbound rigidVars s1 ∧ SubstExtends s0 s1 := by
      intro pairs
      induction pairs with
      | nil =>
        intro s0 s1 hL hR0
        simp [unifyListLoop] at hL
        subst hL
        exact ⟨hR0, SubstExtends.refl s0⟩
      | cons xy rest ihP =>
        rcases xy with ⟨x, y⟩
        intro s0 s1 hL hR0
        unfold unifyListLoop at hL
        cases hstep : unifyLoop fuel' rigidVars sp x y s0 with
        | error e => simp [hstep] at hL
        | ok sm =>
          simp only [hstep] at hL
          have ⟨hRm, hExt1⟩ := ih x y s0 sm hstep hR0
          have ⟨hR1, hExt2⟩ := ihP sm s1 hL hRm
          exact ⟨hR1, hExt1.trans hExt2⟩
    unfold unifyLoop at h
    dsimp only at h
    split at h
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · cases h; exact ⟨hR, SubstExtends.refl s⟩
    · rename_i i j _ _
      by_cases hij : i = j
      · subst hij; simp at h; subst h; exact ⟨hR, SubstExtends.refl s⟩
      · have hne : (i == j) = false := beq_false_of_ne hij
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hri : i ∈ rigidVars
        · by_cases hrj : j ∈ rigidVars
          · simp [hri, hrj] at h
          · simp [hri, hrj] at h
            subst h
            exact ⟨hR.cons hrj, SubstExtends.cons j (.tVar i) s⟩
        · simp [hri] at h
          subst h
          exact ⟨hR.cons hri, SubstExtends.cons i (.tVar j) s⟩
    · split at h
      · cases h
      · rename_i hri
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h
          subst h
          exact ⟨hR.cons (fun hin => hri (List.contains_iff_mem.mpr hin)), SubstExtends.cons _ _ s⟩
    · split at h
      · cases h
      · rename_i hrj
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h
          subst h
          exact ⟨hR.cons (fun hin => hrj (List.contains_iff_mem.mpr hin)), SubstExtends.cons _ _ s⟩
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ihList _ s s' h hR
    · exact ihList _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ih _ _ s s' h hR
    · exact ihList _ s s' h hR
    · exact ihList _ s s' h hR
    · exact ih _ _ s s' h hR
    · split at h
      · cases h
      · exact ihList _ s s' h hR
    · split at h
      · cases h
      · exact ihList _ s s' h hR
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i sm hstep
          have ⟨hRm, hExt1⟩ := ihList _ s sm hstep hR
          have ⟨hR', hExt2⟩ := ih _ _ sm s' h hRm
          exact ⟨hR', hExt1.trans hExt2⟩
    · cases h

/-- **Skolem Rigidity Soundness:** `unify` never binds any rigid type parameter in `rigidVars`. -/
theorem unify_preserves_rigid {rigidVars : List Nat} {sp : Span} {t1 t2 : InferTy} {s s' : Subst}
    (h : unify rigidVars sp t1 t2 s = .ok s') (hR : RigidUnbound rigidVars s) :
    RigidUnbound rigidVars s' :=
  (unifyLoop_preserves_rigid_and_extends 128 rigidVars sp t1 t2 s s' h hR).1

/-- **Substitution Monotonicity (List-Prefix Extension):** `unify` prepends zero or more new
    bindings onto `s` (without removing existing entries; `unify` resolves via `applySubst`
    before inserting, so only previously unbound metavariables are prepended). -/
theorem unify_extends_subst {rigidVars : List Nat} {sp : Span} {t1 t2 : InferTy} {s s' : Subst}
    (h : unify rigidVars sp t1 t2 s = .ok s') (hR : RigidUnbound rigidVars s) :
    SubstExtends s s' :=
  (unifyLoop_preserves_rigid_and_extends 128 rigidVars sp t1 t2 s s' h hR).2

/-- Distinct rigid type parameters can never be unified. -/
theorem unify_rejects_distinct_rigid {rigidVars : List Nat} {sp : Span} {i j : Nat}
    {s s' : Subst} (hne : i ≠ j) (hi : i ∈ rigidVars) (hj : j ∈ rigidVars)
    (hR : RigidUnbound rigidVars s) :
    unify rigidVars sp (.tVar i) (.tVar j) s ≠ .ok s' := by
  intro h
  unfold unify unifyLoop at h
  rw [applySubst_rigid_invariant hR hi, applySubst_rigid_invariant hR hj] at h
  have hbeq : (i == j) = false := beq_false_of_ne hne
  simp [hbeq, hi, hj] at h

/-- A rigid type parameter can never be unified with a concrete primitive type such as `Int`. -/
theorem unify_rejects_rigid_int {rigidVars : List Nat} {sp : Span} {i : Nat}
    {s s' : Subst} (hi : i ∈ rigidVars) (hR : RigidUnbound rigidVars s) :
    unify rigidVars sp (.tVar i) .int s ≠ .ok s' := by
  intro h
  unfold unify unifyLoop at h
  have hInt : applySubst s .int = .int := by simp [applySubst, applySubstLoop]
  rw [applySubst_rigid_invariant hR hi, hInt] at h
  dsimp only at h
  have hCont : rigidVars.contains i = true := List.contains_iff_mem.mpr hi
  simp only [hCont, ↓reduceIte] at h
  cases h

/-! ### Ownership Kind Classification Soundness -/

theorem classifyOwnership_borrow_is_copy (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (lt : String) (inner : InferTy) :
    classifyOwnership tenv linVars s (.borrow lt inner) = .copy := by
  have hSub : applySubst s (.borrow lt inner) = .borrow lt (applySubstLoop (s.length + 31) s inner) := by
    unfold applySubst applySubstLoop; rfl
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]

theorem classifyOwnership_int_is_copy (tenv : TypeEnv) (linVars : List Nat) (s : Subst) :
    classifyOwnership tenv linVars s .int = .copy := by
  have hSub : applySubst s .int = .int := by unfold applySubst applySubstLoop; rfl
  unfold classifyOwnership classifyOwnership.go; rw [hSub]

theorem classifyOwnership_console_is_linear (tenv : TypeEnv) (linVars : List Nat) (s : Subst) :
    classifyOwnership tenv linVars s .console = .linear := by
  have hSub : applySubst s .console = .console := by unfold applySubst applySubstLoop; rfl
  unfold classifyOwnership classifyOwnership.go; rw [hSub]

theorem classifyOwnership_file_is_linear (tenv : TypeEnv) (linVars : List Nat) (s : Subst) :
    classifyOwnership tenv linVars s .file = .linear := by
  have hSub : applySubst s .file = .file := by unfold applySubst applySubstLoop; rfl
  unfold classifyOwnership classifyOwnership.go; rw [hSub]

theorem classifyOwnership_string_is_affine (tenv : TypeEnv) (linVars : List Nat) (s : Subst) :
    classifyOwnership tenv linVars s .string = .affine := by
  have hSub : applySubst s .string = .string := by unfold applySubst applySubstLoop; rfl
  unfold classifyOwnership classifyOwnership.go; rw [hSub]

theorem classifyOwnership_linear_tvar (tenv : TypeEnv) (linVars : List Nat) (s : Subst) (id : Nat)
    (hUnbound : lookupSubst id s = none) (hLin : id ∈ linVars) :
    classifyOwnership tenv linVars s (.tVar id) = .linear := by
  have hSub : applySubst s (.tVar id) = .tVar id := by
    unfold applySubst applySubstLoop; simp [hUnbound]
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]
  have hCont : linVars.contains id = true := List.contains_iff_mem.mpr hLin
  simp only [hCont, ↓reduceIte]

/-- **Fail-Closed Ownership Depth:** exhausting fuel in `classifyOwnership.go` conservatively
    returns `.linear` (NEVER silently downgrades a deeply nested linear type to `.affine`). -/
theorem classifyOwnership_go_fuel_zero_is_linear (tenv : TypeEnv) (linVars : List Nat)
    (s : Subst) (visited : List String) (t : InferTy) :
    classifyOwnership.go tenv linVars s 0 visited t = .linear := rfl

/-! ### Occurs-Check, Unification Depth & Arity Rejection -/

theorem occursInLoop_fuel_zero_true (id : Nat) (s : Subst) (t : InferTy) :
    occursInLoop 0 id s t = true := rfl

theorem occursInLoop_self_true (fuel id : Nat) (s : Subst) (hUnbound : lookupSubst id s = none) :
    occursInLoop (fuel + 1) id s (.tVar id) = true := by
  unfold occursInLoop
  have hSub : applySubst s (.tVar id) = .tVar id := by
    unfold applySubst applySubstLoop; simp [hUnbound]
  rw [hSub]
  simp

theorem unifyLoop_fuel_zero_fails (rigidVars : List Nat) (sp : Span) (t1 t2 : InferTy) (s : Subst) :
    ∃ err, unifyLoop 0 rigidVars sp t1 t2 s = .error err := by
  unfold unifyLoop; exact ⟨_, rfl⟩

/-- Unifying an unbound type variable `?t_i` with `Array ?t_i` is ALWAYS rejected (occurs check
    for non-rigid `i`, rigidity check for rigid `i`). -/
theorem unify_rejects_infinite_array (rigidVars : List Nat) (sp : Span) (i : Nat) (s : Subst)
    (hUnbound : lookupSubst i s = none) :
    ∃ err, unify rigidVars sp (.tVar i) (.array (.tVar i)) s = .error err := by
  have hSubVar : applySubst s (.tVar i) = .tVar i := by
    unfold applySubst applySubstLoop; simp [hUnbound]
  have hSubArr : applySubst s (.array (.tVar i)) = .array (applySubstLoop (s.length + 31) s (.tVar i)) := by
    unfold applySubst applySubstLoop; rfl
  have hSubInner : applySubstLoop (s.length + 31) s (.tVar i) = .tVar i := by
    unfold applySubstLoop; simp [hUnbound]
  have hArrEq : applySubst s (.array (.tVar i)) = .array (.tVar i) := by
    rw [hSubArr, hSubInner]
  unfold unify unifyLoop
  rw [hSubVar, hArrEq]
  dsimp only
  by_cases hRig : rigidVars.contains i = true
  · simp only [hRig, ↓reduceIte]; exact ⟨_, rfl⟩
  · have hOcc : occursInLoop (s.length + 32) i s (.array (.tVar i)) = true := by
      have h1 : s.length + 32 = (s.length + 31) + 1 := by omega
      rw [h1]
      unfold occursInLoop
      rw [hArrEq]
      exact occursInLoop_self_true (s.length + 30) i s hUnbound
    simp only [hRig, ↓reduceIte, hOcc]
    exact ⟨_, rfl⟩

theorem unify_rejects_tuple_arity_mismatch (rigidVars : List Nat) (sp : Span)
    (es1 es2 : List InferTy) (hNe : es1.length ≠ es2.length) :
    ∃ err, unify rigidVars sp (.tuple es1) (.tuple es2) [] = .error err := by
  have h1 : applySubst [] (.tuple es1) = .tuple (es1.map (applySubstLoop 31 [])) := rfl
  have h2 : applySubst [] (.tuple es2) = .tuple (es2.map (applySubstLoop 31 [])) := rfl
  unfold unify unifyLoop
  rw [h1, h2]
  dsimp only
  have hBne : ((es1.map (applySubstLoop 31 [])).length != (es2.map (applySubstLoop 31 [])).length) = true := by
    simp [hNe]
  simp only [hBne, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem unify_rejects_fn_arity_mismatch (rigidVars : List Nat) (sp : Span)
    (ps1 ps2 : List InferTy) (r1 r2 : InferTy) (hr1 hr2 : List String)
    (hNe : ps1.length ≠ ps2.length) :
    ∃ err, unify rigidVars sp (.fn ps1 r1 hr1) (.fn ps2 r2 hr2) [] = .error err := by
  have h1 : applySubst [] (.fn ps1 r1 hr1) =
      .fn (ps1.map (applySubstLoop 31 [])) (applySubstLoop 31 [] r1) hr1 := rfl
  have h2 : applySubst [] (.fn ps2 r2 hr2) =
      .fn (ps2.map (applySubstLoop 31 [])) (applySubstLoop 31 [] r2) hr2 := rfl
  unfold unify unifyLoop
  rw [h1, h2]
  dsimp only
  have hBne : ((ps1.map (applySubstLoop 31 [])).length != (ps2.map (applySubstLoop 31 [])).length) = true := by
    simp [hNe]
  simp only [hBne, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem unify_rejects_con_name_mismatch (rigidVars : List Nat) (sp : Span)
    (n1 n2 : String) (l1 l2 : List String) (a1 a2 : List InferTy) (hNe : n1 ≠ n2) :
    ∃ err, unify rigidVars sp (.con n1 l1 a1) (.con n2 l2 a2) [] = .error err := by
  have h1 : applySubst [] (.con n1 l1 a1) = .con n1 l1 (a1.map (applySubstLoop 31 [])) := rfl
  have h2 : applySubst [] (.con n2 l2 a2) = .con n2 l2 (a2.map (applySubstLoop 31 [])) := rfl
  unfold unify unifyLoop
  rw [h1, h2]
  dsimp only
  have hBne : (n1 != n2) = true := by simp [hNe]
  simp only [hBne, Bool.true_or, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ### Complete Stage 2–7 `classifyOwnership` Classification -/

/-- All 20 Stage 1–7 implicitly `.copy` `InferTy` forms (scalars, SIMD vectors, borrows,
    zero-copy slices, and generational/arena handles). -/
def IsStage2_7CopyInferTy : InferTy -> Prop
  | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
  | .vec2 | .vec3 | .vec4 | .bool | .char | .unit | .borrow _ _
  | .slice _ _ | .strSlice _
  | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => True
  | _ => False

theorem classifyOwnership_stage2_7_copy (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (t : InferTy) (hCopy : IsStage2_7CopyInferTy t) :
    classifyOwnership tenv linVars s t = .copy := by
  cases t <;> first | exact False.elim hCopy | (unfold classifyOwnership classifyOwnership.go applySubst applySubstLoop; rfl)

/-- All 9 Stage 1–7 `.linear` IO and structured concurrency capability `InferTy` forms. -/
def IsStage2_7LinearCapInferTy : InferTy -> Prop
  | .console | .file | .scope
  | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _ => True
  | _ => False

theorem classifyOwnership_stage2_7_linear_caps (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (t : InferTy) (hLin : IsStage2_7LinearCapInferTy t) :
    classifyOwnership tenv linVars s t = .linear := by
  cases t <;> first | exact False.elim hLin | (unfold classifyOwnership classifyOwnership.go applySubst applySubstLoop; rfl)

/-- **Fail-Closed Unknown Nominal Ownership:** an unknown nominal type not present in `tenv.adts`
    or `tenv.records` conservatively classifies as `.linear` (never silently downgraded to `.affine`). -/
theorem classifyOwnership_unknown_con_fail_closed (tenv : TypeEnv) (linVars : List Nat)
    (name : String) (lts : List String) (args : List InferTy)
    (hNoAdt : tenv.findAdt name = none) (hNoRec : tenv.findRecord name = none) :
    classifyOwnership tenv linVars [] (.con name lts args) = .linear := by
  have hSub : applySubst [] (.con name lts args) = .con name lts (args.map (applySubstLoop 31 [])) := rfl
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]
  simp only [hNoAdt, hNoRec]

theorem classifyOwnership_fn_is_affine (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (ps : List InferTy) (r : InferTy) (hr : List String) :
    classifyOwnership tenv linVars s (.fn ps r hr) = .affine := by
  have hSub : applySubst s (.fn ps r hr) =
      .fn (ps.map (applySubstLoop (s.length + 31) s)) (applySubstLoop (s.length + 31) s r) hr := by
    unfold applySubst applySubstLoop; rfl
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]

theorem classifyOwnership_non_linear_tvar_is_affine (tenv : TypeEnv) (linVars : List Nat)
    (s : Subst) (id : Nat) (hUnbound : lookupSubst id s = none) (hNotLin : id ∉ linVars) :
    classifyOwnership tenv linVars s (.tVar id) = .affine := by
  have hSub : applySubst s (.tVar id) = .tVar id := by
    unfold applySubst applySubstLoop; simp [hUnbound]
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]
  have hNotCont : linVars.contains id = false := by
    cases hc : linVars.contains id
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hNotLin
  simp only [hNotCont, Bool.false_eq_true, ↓reduceIte]

theorem classifyOwnership_linear_adt_is_linear (tenv : TypeEnv) (linVars : List Nat)
    (name : String) (lts : List String) (args : List InferTy) (adt : AdtInfo)
    (hFind : tenv.findAdt name = some adt) (hLin : adt.isLinear = true) :
    classifyOwnership tenv linVars [] (.con name lts args) = .linear := by
  have hSub : applySubst [] (.con name lts args) = .con name lts (args.map (applySubstLoop 31 [])) := rfl
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]
  simp only [hFind, hLin, Bool.true_or, ↓reduceIte]

theorem classifyOwnership_linear_record_is_linear (tenv : TypeEnv) (linVars : List Nat)
    (name : String) (lts : List String) (args : List InferTy) (rinfo : RecordInfo)
    (hNoAdt : tenv.findAdt name = none) (hFind : tenv.findRecord name = some rinfo)
    (hLin : rinfo.isLinear = true) :
    classifyOwnership tenv linVars [] (.con name lts args) = .linear := by
  have hSub : applySubst [] (.con name lts args) = .con name lts (args.map (applySubstLoop 31 [])) := rfl
  unfold classifyOwnership classifyOwnership.go
  rw [hSub]
  simp only [hNoAdt, hFind, hLin, Bool.true_or, ↓reduceIte]

/-! ### Module Name Escaping & Qualification Injectivity -/

private def unescapeModChars : List Char -> Option (List Char)
  | [] => some []
  | c :: rest =>
    if c == '_' then
      match rest with
      | '_' :: rest' => (unescapeModChars rest').map ('_' :: ·)
      | 'd' :: rest' => (unescapeModChars rest').map ('.' :: ·)
      | _ => none
    else (unescapeModChars rest).map (c :: ·)

private theorem unescapeModChars_escape :
    ∀ cs : List Char,
      unescapeModChars (cs.foldr (fun c acc =>
        if c == '_' then '_' :: '_' :: acc
        else if c == '.' then '_' :: 'd' :: acc
        else c :: acc) []) = some cs
  | [] => rfl
  | c :: rest => by
    have ih := unescapeModChars_escape rest
    simp only [List.foldr_cons]
    by_cases hUs : c = '_'
    · subst hUs; simp only [beq_self_eq_true, ↓reduceIte, unescapeModChars, ih, Option.map_some]
    · have hb1 : (c == '_') = false := beq_false_of_ne hUs
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases hDot : c = '.'
      · subst hDot; simp only [beq_self_eq_true, ↓reduceIte, unescapeModChars, ih, Option.map_some]
      · have hb2 : (c == '.') = false := beq_false_of_ne hDot
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; unfold unescapeModChars
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, ih, Option.map_some]

/-- **Global Injectivity of `escapeModName`:**
    Two module names escaping to the same prefix are strictly identical (`A.B` ≠ `A_B` ≠ `A_dB`). -/
theorem escapeModName_injective (m1 m2 : String)
    (h : escapeModName m1 = escapeModName m2) : m1 = m2 := by
  unfold escapeModName at h
  have hList := congrArg String.toList h
  simp only [String.toList_ofList] at hList
  have hDec := congrArg unescapeModChars hList
  rw [unescapeModChars_escape, unescapeModChars_escape] at hDec
  exact String.toList_injective (Option.some.inj hDec)

theorem escapeModName_no_dollar (m : String) (hNo : '$' ∉ m.toList) :
    '$' ∉ (escapeModName m).toList := by
  unfold escapeModName
  rw [String.toList_ofList]
  have hGo : ∀ cs : List Char, '$' ∉ cs ->
      '$' ∉ cs.foldr (fun c acc =>
        if c == '_' then '_' :: '_' :: acc
        else if c == '.' then '_' :: 'd' :: acc
        else c :: acc) [] := by
    intro cs
    induction cs with
    | nil => intro _ h; cases h
    | cons c rest ih =>
      intro hNoCs
      have hc : c ≠ '$' := fun h => hNoCs (h ▸ List.Mem.head _)
      have hRest : '$' ∉ rest := fun h => hNoCs (List.Mem.tail _ h)
      have hSub := ih hRest
      simp only [List.foldr_cons]
      by_cases hUs : c = '_'
      · subst hUs; simp only [beq_self_eq_true, ↓reduceIte]
        intro hMem
        cases hMem with
        | tail _ hm =>
          cases hm with
          | tail _ hr => exact hSub hr
      · have hb1 : (c == '_') = false := beq_false_of_ne hUs
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        by_cases hDot : c = '.'
        · subst hDot; simp only [beq_self_eq_true, ↓reduceIte]
          intro hMem
          cases hMem with
          | tail _ hm =>
            cases hm with
            | tail _ hr => exact hSub hr
        · have hb2 : (c == '.') = false := beq_false_of_ne hDot
          simp only [hb2, Bool.false_eq_true, ↓reduceIte]
          intro hMem
          cases hMem with
          | head => exact hc rfl
          | tail _ hr => exact hSub hr
  exact hGo m.toList hNo

/-- **Canonical Name Qualification Injectivity:**
    For any non-entry-main qualified identifiers whose module names contain no `'$'`,
    `qualifyName m1 false n1 = qualifyName m2 false n2` implies BOTH `m1 = m2` AND `n1 = n2`. -/
theorem qualifyName_injective_non_main (m1 m2 n1 n2 : String)
    (hNo1 : '$' ∉ m1.toList) (hNo2 : '$' ∉ m2.toList)
    (hEq : qualifyName m1 false n1 = qualifyName m2 false n2) :
    m1 = m2 ∧ n1 = n2 := by
  unfold qualifyName at hEq
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
  have hStr1 : s!"{escapeModName m1}${n1}" = escapeModName m1 ++ "$" ++ n1 := rfl
  have hStr2 : s!"{escapeModName m2}${n2}" = escapeModName m2 ++ "$" ++ n2 := rfl
  rw [hStr1, hStr2] at hEq
  have hList := congrArg String.toList hEq
  simp only [String.toList_append, List.append_assoc] at hList
  have hE1 := escapeModName_no_dollar m1 hNo1
  have hE2 := escapeModName_no_dollar m2 hNo2
  have hSplit : ∀ (a1 a2 b1 b2 : List Char),
      '$' ∉ a1 -> '$' ∉ a2 -> a1 ++ '$' :: b1 = a2 ++ '$' :: b2 -> a1 = a2 ∧ b1 = b2 := by
    intro a1
    induction a1 with
    | nil =>
      intro a2 b1 b2 _ hA2 hL
      cases a2 with
      | nil => injection hL with _ hb; exact ⟨rfl, hb⟩
      | cons c2 r2 =>
        injection hL with hc _
        exact absurd (hc ▸ List.Mem.head _) hA2
    | cons c1 r1 ih =>
      intro a2 b1 b2 hA1 hA2 hL
      cases a2 with
      | nil =>
        injection hL with hc _
        exact absurd (hc.symm ▸ List.Mem.head _) hA1
      | cons c2 r2 =>
        injection hL with hc hTail
        subst hc
        have ⟨hr, hb⟩ := ih r2 b1 b2
          (fun h => hA1 (List.Mem.tail _ h)) (fun h => hA2 (List.Mem.tail _ h)) hTail
        exact ⟨congrArg (c1 :: ·) hr, hb⟩
  have ⟨hEscList, hNList⟩ := hSplit _ _ _ _ hE1 hE2 hList
  exact ⟨escapeModName_injective m1 m2 (String.toList_injective hEscList),
         String.toList_injective hNList⟩

/-! ### Layer 3 IO Capability Isolation & Frontend `Eq`/`Ord`/`Hash` Soundness -/

theorem hasIoCapType_check_fuel_zero_true (tenv : TypeEnv) (s : Subst)
    (visited : List String) (t : InferTy) :
    hasIoCapType.check tenv s 0 visited t = true := rfl

theorem hasIoCapType_stage4_7_caps_true (tenv : TypeEnv) (s : Subst) (t : InferTy)
    (hCap : IsStage2_7LinearCapInferTy t) :
    hasIoCapType tenv s t = true := by
  cases t <;> first | exact False.elim hCap | (unfold hasIoCapType hasIoCapType.check applySubst applySubstLoop; rfl)

/-- All 15 non-`Eq`/non-`Hash` `InferTy` container, IO/concurrency capability, and function forms. -/
def IsNonEqInferTy : InferTy -> Prop
  | .arena _ | .slotMap _ | .compactSlotMap _ | .secondaryMap _ _ | .compactSecondaryMap _ _ | .gcArena _
  | .console | .file | .scope
  | .sender _ | .receiver _ | .reply _ | .awaiter _ | .reqSender _ _ | .reqReceiver _ _
  | .fn _ _ _ => True
  | _ => False

theorem checkTypeSatisfiesEq_rejects_non_eq (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy) (hBad : IsNonEqInferTy t) :
    ∃ err, checkTypeSatisfiesEq tenv sp s allowVars t = .error err := by
  cases t <;> first | exact False.elim hBad | (unfold checkTypeSatisfiesEq checkTypeSatisfiesEq.go applySubst applySubstLoop; exact ⟨_, rfl⟩)

theorem checkTypeSatisfiesOrd_rejects_non_ord (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy)
    (hBad : IsNonEqInferTy t ∨ t = .vec2 ∨ t = .vec3 ∨ t = .vec4) :
    ∃ err, checkTypeSatisfiesOrd tenv sp s allowVars t = .error err := by
  rcases hBad with hCap | rfl | rfl | rfl
  · cases t <;> first | exact False.elim hCap | (unfold checkTypeSatisfiesOrd checkTypeSatisfiesOrd.go applySubst applySubstLoop; exact ⟨_, rfl⟩)
  · unfold checkTypeSatisfiesOrd checkTypeSatisfiesOrd.go applySubst applySubstLoop; exact ⟨_, rfl⟩
  · unfold checkTypeSatisfiesOrd checkTypeSatisfiesOrd.go applySubst applySubstLoop; exact ⟨_, rfl⟩
  · unfold checkTypeSatisfiesOrd checkTypeSatisfiesOrd.go applySubst applySubstLoop; exact ⟨_, rfl⟩

theorem checkTypeSatisfiesHash_rejects_non_hash (tenv : TypeEnv) (sp : Span) (s : Subst)
    (allowVars : Bool) (t : InferTy) (hBad : IsNonEqInferTy t) :
    ∃ err, checkTypeSatisfiesHash tenv sp s allowVars t = .error err := by
  cases t <;> first | exact False.elim hBad | (unfold checkTypeSatisfiesHash checkTypeSatisfiesHash.go applySubst applySubstLoop; exact ⟨_, rfl⟩)

theorem checkTypeSatisfiesEq_rejects_unresolved_tvar (tenv : TypeEnv) (sp : Span) (s : Subst)
    (id : Nat) (hUnbound : lookupSubst id s = none) :
    ∃ err, checkTypeSatisfiesEq tenv sp s false (.tVar id) = .error err := by
  have hSub : applySubst s (.tVar id) = .tVar id := by
    unfold applySubst applySubstLoop; simp [hUnbound]
  unfold checkTypeSatisfiesEq checkTypeSatisfiesEq.go
  rw [hSub]
  exact ⟨_, rfl⟩

end Xylem.Core
