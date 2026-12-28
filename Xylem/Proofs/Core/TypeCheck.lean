import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Extrinsic Lean 4 soundness proofs for the Hindley–Milner unifier & ownership kind classifier
(`Xylem/Core/TypeCheck.lean`):
- `unify_preserves_rigid`: unification NEVER binds any rigid skolem type parameter.
- `unify_extends_subst`: unification is strictly monotonic (preserves all prior bindings).
- `unify_rejects_distinct_rigid` & `unify_rejects_rigid_concrete`: skolem rigidity rejection.
- `applySubst_rigid_invariant`: unbound rigid type variables are invariant under `applySubst`.
- `classifyOwnership_*`: borrows & scalars are strictly `.copy`, `Console`/`File` are strictly
  `.linear`, `String` is `.affine`, and unbound `linear a` type variables classify as `.linear`.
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

end Xylem.Core
