import Xylem.Core.Isar
import Xylem.Proofs.Core.HolKernel

namespace Xylem.Proofs.Core.Isar

open Xylem.Core

/-!
Extrinsic Lean 4 verification theorems for Layer 1 (`Xylem.Core.Isar`):
1. `by hammer` placeholders are unconditionally rejected by `runTactic` and verification.
2. Strict `requires` boundary enforcement on unverified Layer 2 (`format`) / Layer 3 (`shell`)
   modules and rejection of proof files on Layer 3 (`shell`) / Layer 4 (`ffi`) modules.
3. Monotonic fixed-point taint-closure soundness (`closeTaintLoop` / `stripTaintedTheory`):
   all `partial` functions, recursive functions with undischarged `decreases` VCs, and EVERY
   transitive caller are stripped from `thy.defs` before checking any obligation or theorem.
4. Opaque-export non-leakage (`termLeaksPrivateChecked` / `buildVerifiedInterface`):
   fail-closed fuel-0 handling, zero private-function or hidden-constructor leakage into
   `exposedDefs` or `theorems`, exported-only `preconds`, and closed (`hyps = []`) exported theorems.
5. Layer 1 (`core`) completeness & closed-theorem preservation in `verifyModuleWithInterface`.
Zero `sorry`, zero `admit`, zero custom axioms.
-/

/-! ### 1. `by hammer` Rejection & Layer Boundary Guards -/

/-- `runTactic` ALWAYS rejects unreplaced `by hammer` placeholders (proof synthesis is strictly
    offline; the LCF verifier never invokes external solvers or trusts `by hammer`). -/
theorem runTactic_rejects_hammer (file : String) (line : Nat) (thy : HolTheory)
    (namedHyps : List (String × HolTerm)) (provedThms : List (String × Thm)) (goal : HolTerm) (start stop : Nat) :
    ∃ err, runTactic file line thy namedHyps provedThms (.hammer start stop) goal = .error err :=
  ⟨_, rfl⟩

/-- Replay of a tactic or a structured plan never changes the target conclusion
    or depends on a premise outside the captured context. -/
theorem replayHammerProof_exact (target : HammerTarget) (text : String) (th : Thm)
    (h : replayHammerProof target text = .ok th) :
    alphaEq 1024 th.concl target.goal = true ∧
    ∀ p ∈ th.hyps, ∃ q ∈ target.hyps, alphaEq 1024 p q.2 = true := by
  unfold replayHammerProof at h
  split at h
  · contradiction
  · split at h
    · cases h
      rename_i ok
      simpa only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] using ok
    · contradiction

private theorem verifyModuleBody_enforces_requires_boundary
    (tm : TModule) (proofFile? proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases autoDischarge : Bool)
    (v : String × Span)
    (hLayer : tm.layer = .format ∨ tm.layer = .shell)
    (hViol : findRequiresBoundaryViolation tm (activePreconds false upstreamIfaces) = some v) :
    ∃ err,
      verifyModuleBody tm proofFile? proofSrc? noTrapsInCore upstreamIfaces
        checkExplicitDecreases autoDischarge = .error err := by
  unfold verifyModuleBody
  have hCond : (tm.layer == .format || tm.layer == .shell) = true := by
    rcases hLayer with h | h <;> rw [h] <;> decide
  simp only [hCond, ↓reduceIte, hViol, throw, throwThe, MonadExceptOf.throw]
  exact ⟨_, rfl⟩

/-- `verifyModuleWithInterface` ALWAYS rejects unverified Layer 2 (`format`) or Layer 3 (`shell`)
    modules when `findRequiresBoundaryViolation` detects a call/reference to an upstream
    `requires`-guarded `core` function. -/
theorem verifyModuleWithInterface_enforces_requires_boundary
    (tm : TModule) (proofFile? proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases autoDischarge : Bool)
    (v : String × Span)
    (hLayer : tm.layer = .format ∨ tm.layer = .shell)
    (hViol : findRequiresBoundaryViolation tm (activePreconds false upstreamIfaces) = some v) :
    ∃ err,
      verifyModuleWithInterface tm proofFile? proofSrc? noTrapsInCore upstreamIfaces
        checkExplicitDecreases autoDischarge = .error err := by
  unfold verifyModuleWithInterface
  split
  · exact ⟨_, rfl⟩
  · exact verifyModuleBody_enforces_requires_boundary _ _ _ _ _ _ _ v hLayer hViol

private theorem verifyModuleBody_rejects_shell_ffi_proof
    (tm : TModule) (pf : String) (proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases autoDischarge : Bool)
    (hLayer : tm.layer = .shell ∨ tm.layer = .ffi) :
    ∃ err,
      verifyModuleBody tm (some pf) proofSrc? noTrapsInCore upstreamIfaces
        checkExplicitDecreases autoDischarge = .error err := by
  unfold verifyModuleBody
  rcases hLayer with hShell | hFfi
  · simp only [hShell]
    cases hViol : findRequiresBoundaryViolation tm (activePreconds false upstreamIfaces) with
    | some _ => exact ⟨_, rfl⟩
    | none => exact ⟨_, rfl⟩
  · simp only [hFfi]
    exact ⟨_, rfl⟩

/-- `verifyModuleWithInterface` ALWAYS rejects attaching a `.hol` proof file to Layer 3 (`shell`)
    or Layer 4 (`ffi`) modules (which have no HOL semantics). -/
theorem verifyModuleWithInterface_rejects_shell_ffi_proof
    (tm : TModule) (pf : String) (proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases autoDischarge : Bool)
    (hLayer : tm.layer = .shell ∨ tm.layer = .ffi) :
    ∃ err,
      verifyModuleWithInterface tm (some pf) proofSrc? noTrapsInCore upstreamIfaces
        checkExplicitDecreases autoDischarge = .error err := by
  unfold verifyModuleWithInterface
  split
  · exact ⟨_, rfl⟩
  · exact verifyModuleBody_rejects_shell_ffi_proof _ _ _ _ _ _ _ hLayer

/-! ### 2. Fixed-Point Taint-Closure Soundness (`closeTaintLoop` & `stripTaintedTheory`) -/

/-- Fail-closed fuel exhaustion: `termConstRefsChecked` returns `fallback` (all local defs)
    at fuel 0 so overly deep terms conservatively taint rather than missing calls. -/
theorem termConstRefsChecked_fuel_zero (fallback : List String) (t : HolTerm) :
    termConstRefsChecked fallback 0 t = fallback := rfl

/-- `closeTaintLoop` is monotonic: every initially tainted name remains tainted after any
    number of iterations. -/
theorem closeTaintLoop_mono (defRefMap : List (String × List String)) :
    ∀ (steps : Nat) (tainted : List String) (x : String),
      x ∈ tainted -> x ∈ closeTaintLoop defRefMap steps tainted
  | 0, tainted, x, hx => hx
  | s' + 1, tainted, x, hx => by
    unfold closeTaintLoop
    dsimp only
    split
    · exact hx
    · exact closeTaintLoop_mono defRefMap s' _ x (List.mem_append.mpr (Or.inr hx))

private theorem list_filter_length_lt_of_mem {α : Type} (p q : α -> Bool)
    (hImp : ∀ x, q x = true -> p x = true) :
    ∀ (xs : List α) (a : α), a ∈ xs -> p a = true -> q a = false ->
      (xs.filter q).length < (xs.filter p).length
  | [], _, hMem, _, _ => by cases hMem
  | x :: xs, a, hMem, hPa, hQa => by
    cases hMem with
    | head =>
      simp only [List.filter_cons, hPa, hQa, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      have hLe : ∀ (ys : List α), (ys.filter q).length ≤ (ys.filter p).length := by
        intro ys
        induction ys with
        | nil => simp
        | cons y yr ihY =>
          simp only [List.filter_cons]
          cases hqy : q y with
          | true =>
            have hpy := hImp y hqy
            simp only [hpy, ↓reduceIte, List.length_cons]
            omega
          | false =>
            cases hpy : p y <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      have := hLe xs
      omega
    | tail _ hTail =>
      have hSub := list_filter_length_lt_of_mem p q hImp xs a hTail hPa hQa
      simp only [List.filter_cons]
      cases hqx : q x with
      | true =>
        have hpx := hImp x hqx
        simp only [hpx, ↓reduceIte, List.length_cons]
        omega
      | false =>
        cases hpx : p x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem list_filterMap_nonempty_mem {α β : Type} (f : α -> Option β) (xs : List α)
    (hNe : (xs.filterMap f).isEmpty = false) :
    ∃ a b, a ∈ xs ∧ f a = some b := by
  induction xs with
  | nil => simp at hNe
  | cons x xr ih =>
    simp only [List.filterMap_cons] at hNe
    cases hfx : f x with
    | some b => exact ⟨x, b, List.Mem.head _, hfx⟩
    | none =>
      simp only [hfx] at hNe
      obtain ⟨a, b, ha, hfa⟩ := ih hNe
      exact ⟨a, b, List.Mem.tail _ ha, hfa⟩

private theorem mem_of_contains_true {xs : List String} {x : String}
    (h : xs.contains x = true) : x ∈ xs := by
  exact List.contains_iff_mem.mp h

private theorem contains_true_of_mem {xs : List String} {x : String}
    (h : x ∈ xs) : xs.contains x = true := by
  exact List.contains_iff_mem.mpr h

private theorem not_mem_of_contains_false {xs : List String} {x : String}
    (h : xs.contains x = false) : x ∉ xs := by
  intro hm
  have hc := contains_true_of_mem hm
  rw [h] at hc; cases hc

/-- **Exact Quiescence & Fixed-Point Theorem for `closeTaintLoop`:**
    Whenever `steps` exceeds the number of currently-untainted definitions in `defRefMap`
    (in particular, `steps = defRefMap.length + 1`, which `stripTaintedTheory` uses!),
    `closeTaintLoop` ALWAYS reaches a true fixed point: every `(dn, refs) ∈ defRefMap`
    referencing ANY tainted name `r ∈ refs` MUST ITSELF be tainted! -/
theorem closeTaintLoop_fixpoint (defRefMap : List (String × List String)) :
    ∀ (steps : Nat) (tainted : List String),
      ((defRefMap.map Prod.fst).filter (fun n => !tainted.contains n)).length < steps ->
      ∀ dn refs, (dn, refs) ∈ defRefMap ->
      ∀ r ∈ refs, r ∈ closeTaintLoop defRefMap steps tainted ->
        dn ∈ closeTaintLoop defRefMap steps tainted
  | 0, _, hLt => by omega
  | s' + 1, tainted, hLt => by
    intro dn refs hInMap r hr hRTaint
    let newlyTainted := defRefMap.filterMap fun (dn0, refs0) =>
      if !tainted.contains dn0 && refs0.any (tainted.contains ·) then some dn0 else none
    have hDef : closeTaintLoop defRefMap (s' + 1) tainted =
        if newlyTainted.isEmpty then tainted
        else closeTaintLoop defRefMap s' (newlyTainted ++ tainted) := rfl
    rw [hDef] at hRTaint ⊢
    cases hEmpty : newlyTainted.isEmpty with
    | true =>
      simp only [hEmpty, ↓reduceIte] at hRTaint ⊢
      by_cases hDn : dn ∈ tainted
      · exact hDn
      · exfalso
        have hDnNotC : tainted.contains dn = false := by
          cases hc : tainted.contains dn with
          | false => rfl
          | true => exact absurd (mem_of_contains_true hc) hDn
        have hAnyR : refs.any (tainted.contains ·) = true :=
          List.any_eq_true.mpr ⟨r, hr, contains_true_of_mem hRTaint⟩
        have hMemNew : dn ∈ newlyTainted := by
          refine List.mem_filterMap.mpr ⟨(dn, refs), hInMap, ?_⟩
          dsimp only
          simp only [hDnNotC, Bool.not_false, hAnyR, Bool.and_self, ↓reduceIte]
        cases hNT : newlyTainted with
        | nil => rw [hNT] at hMemNew; cases hMemNew
        | cons _ _ => rw [hNT] at hEmpty; simp at hEmpty
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hRTaint ⊢
      obtain ⟨⟨dn0, refs0⟩, dn1, hIn0, hSome0⟩ := list_filterMap_nonempty_mem _ defRefMap hEmpty
      dsimp only at hSome0
      split at hSome0
      · rename_i hCond0
        injection hSome0 with hEqDn
        subst hEqDn
        rcases Bool.and_eq_true_iff.mp hCond0 with ⟨hNotOld, _⟩
        have hNotC : tainted.contains dn0 = false := by
          cases h : tainted.contains dn0 with
          | false => rfl
          | true => rw [h] at hNotOld; cases hNotOld
        have hInNew : dn0 ∈ newlyTainted := by
          refine List.mem_filterMap.mpr ⟨(dn0, refs0), hIn0, ?_⟩
          dsimp only
          simp only [hCond0, ↓reduceIte]
        have hInNext : (newlyTainted ++ tainted).contains dn0 = true :=
          contains_true_of_mem (List.mem_append.mpr (Or.inl hInNew))
        have hShrink :
            ((defRefMap.map Prod.fst).filter (fun n => !(newlyTainted ++ tainted).contains n)).length <
            ((defRefMap.map Prod.fst).filter (fun n => !tainted.contains n)).length := by
          refine list_filter_length_lt_of_mem
            (fun n => !tainted.contains n)
            (fun n => !(newlyTainted ++ tainted).contains n)
            ?_ (defRefMap.map Prod.fst) dn0
            (List.mem_map.mpr ⟨(dn0, refs0), hIn0, rfl⟩)
            (by rw [hNotC]; rfl)
            (by rw [hInNext]; rfl)
          intro x hq
          cases hc : tainted.contains x with
          | false => rfl
          | true =>
            have hxIn : (newlyTainted ++ tainted).contains x = true :=
              contains_true_of_mem (List.mem_append.mpr (Or.inr (mem_of_contains_true hc)))
            rw [hxIn] at hq; cases hq
        have hSubLt :
            ((defRefMap.map Prod.fst).filter (fun n => !(newlyTainted ++ tainted).contains n)).length < s' := by
          omega
        exact closeTaintLoop_fixpoint defRefMap s' (newlyTainted ++ tainted) hSubLt
          dn refs hInMap r hr hRTaint
      · cases hSome0

private theorem filter_length_le {α : Type} (p : α -> Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xr ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Skipping the graph walk without roots is extensionally the full taint filter. -/
theorem stripFromSeeds_eq (thy : HolTheory) (seeds : List String) :
    stripFromSeeds thy seeds =
      let refs := thy.defs.map fun d => (d.name, termConstRefsChecked (thy.defs.map (·.name)) 1024 d.body)
      let tainted := closeTaintLoop refs (thy.defs.length + 1) seeds
      { thy with defs := thy.defs.filter (fun d => !tainted.contains d.name) } := by
  cases seeds with
  | cons => rfl
  | nil =>
    have noRoots (refs : List (String × List String)) (n : Nat) : closeTaintLoop refs (n+1) [] = [] := by
      rw [closeTaintLoop]
      simp
    simp [stripFromSeeds, noRoots, List.filter_eq_self.mpr]

/-- Every `partial` function in `tm` is guaranteed to be stripped from `stripTaintedTheory`. -/
theorem stripTaintedTheory_strips_partial (tm : TModule) (thy : HolTheory)
    (obligations : List ProofObligation) (doneVCs : List (String × Thm))
    (f : TFn) (hf : f ∈ tm.functions) (hPart : f.isPartial = true) :
    ∀ d ∈ (stripTaintedTheory tm thy obligations doneVCs).defs, d.name ≠ f.displayName := by
  intro d hd hEq
  unfold stripTaintedTheory at hd
  simp only [stripFromSeeds_eq] at hd
  rcases List.mem_filter.mp hd with ⟨_, hNotTaint⟩
  let defRefMap := thy.defs.map fun df => (df.name, termConstRefsChecked (thy.defs.map (·.name)) 1024 df.body)
  let initTainted :=
    (tm.functions.filterMap fun g => if g.isPartial then some g.displayName else none) ++
    (obligations.filterMap fun vc =>
      if vc.kind == "decreases" && !(doneVCs.any (fun (n, _) => n == vc.name)) then
        some vc.fnName
      else none)
  have hInInit : f.displayName ∈ initTainted := by
    apply List.mem_append.mpr; left
    exact List.mem_filterMap.mpr ⟨f, hf, by simp [hPart]⟩
  have hTainted := closeTaintLoop_mono defRefMap (thy.defs.length + 1) initTainted f.displayName hInInit
  have hC := contains_true_of_mem hTainted
  change !(closeTaintLoop defRefMap (thy.defs.length + 1) initTainted).contains d.name = true at hNotTaint
  rw [hEq, hC] at hNotTaint
  cases hNotTaint

/-- Every function with an undischarged `decreases` obligation is guaranteed to be stripped
    from `stripTaintedTheory` (preventing circular termination proofs!). -/
theorem stripTaintedTheory_strips_undischarged_decreases (tm : TModule) (thy : HolTheory)
    (obligations : List ProofObligation) (doneVCs : List (String × Thm))
    (vc : ProofObligation) (hvc : vc ∈ obligations)
    (hKind : vc.kind = "decreases")
    (hPending : doneVCs.any (fun (n, _) => n == vc.name) = false) :
    ∀ d ∈ (stripTaintedTheory tm thy obligations doneVCs).defs, d.name ≠ vc.fnName := by
  intro d hd hEq
  unfold stripTaintedTheory at hd
  simp only [stripFromSeeds_eq] at hd
  rcases List.mem_filter.mp hd with ⟨_, hNotTaint⟩
  let defRefMap := thy.defs.map fun df => (df.name, termConstRefsChecked (thy.defs.map (·.name)) 1024 df.body)
  let initTainted :=
    (tm.functions.filterMap fun g => if g.isPartial then some g.displayName else none) ++
    (obligations.filterMap fun vc0 =>
      if vc0.kind == "decreases" && !(doneVCs.any (fun (n, _) => n == vc0.name)) then
        some vc0.fnName
      else none)
  have hInInit : vc.fnName ∈ initTainted := by
    apply List.mem_append.mpr; right
    exact List.mem_filterMap.mpr ⟨vc, hvc, by simp [hKind, hPending]⟩
  have hTainted := closeTaintLoop_mono defRefMap (thy.defs.length + 1) initTainted vc.fnName hInInit
  have hC := contains_true_of_mem hTainted
  change !(closeTaintLoop defRefMap (thy.defs.length + 1) initTainted).contains d.name = true at hNotTaint
  rw [hEq, hC] at hNotTaint
  cases hNotTaint

theorem stripFromSeeds_closed_under_calls (thy : HolTheory) (initTainted : List String)
    (d d' : HolFnDef) (hdSurv : d ∈ (stripFromSeeds thy initTainted).defs)
    (hd'In : d' ∈ thy.defs)
    (hCalls : d'.name ∈ termConstRefsChecked (thy.defs.map (·.name)) 1024 d.body) :
    d' ∈ (stripFromSeeds thy initTainted).defs := by
  simp only [stripFromSeeds_eq] at hdSurv ⊢
  rcases List.mem_filter.mp hdSurv with ⟨hdIn, hNotTaintD⟩
  apply List.mem_filter.mpr
  refine ⟨hd'In, ?_⟩
  let allDefNames := thy.defs.map (·.name)
  let defRefMap := thy.defs.map fun df => (df.name, termConstRefsChecked allDefNames 1024 df.body)
  let finalTainted := closeTaintLoop defRefMap (thy.defs.length + 1) initTainted
  change !finalTainted.contains d'.name = true
  cases hC : finalTainted.contains d'.name with
  | false => rfl
  | true =>
    exfalso
    have hD'Taint : d'.name ∈ finalTainted := mem_of_contains_true hC
    have hStepBound :
        ((defRefMap.map Prod.fst).filter (fun n => !initTainted.contains n)).length < thy.defs.length + 1 := by
      have h1 := filter_length_le (fun n => !initTainted.contains n) (defRefMap.map Prod.fst)
      have hLen : (defRefMap.map Prod.fst).length = thy.defs.length := by
        simp [defRefMap]
      omega
    have hDInMap : (d.name, termConstRefsChecked allDefNames 1024 d.body) ∈ defRefMap :=
      List.mem_map.mpr ⟨d, hdIn, rfl⟩
    have hDTaint : d.name ∈ finalTainted :=
      closeTaintLoop_fixpoint defRefMap (thy.defs.length + 1) initTainted hStepBound
        d.name (termConstRefsChecked allDefNames 1024 d.body) hDInMap d'.name hCalls hD'Taint
    have hCD : finalTainted.contains d.name = true := contains_true_of_mem hDTaint
    change !finalTainted.contains d.name = true at hNotTaintD
    rw [hCD] at hNotTaintD
    cases hNotTaintD

/-- **Transitive Call Closure of `stripTaintedTheory`:**
    No definition `d` surviving in `(stripTaintedTheory tm thy obligations doneVCs).defs`
    can EVER call (directly or transitively) ANY definition `d'` from `thy.defs` that was
    stripped! Equivalently, if `d` survives and `d.body` references `d'.name`, then `d'`
    MUST also survive. -/
theorem stripTaintedTheory_closed_under_calls (tm : TModule) (thy : HolTheory)
    (obligations : List ProofObligation) (doneVCs : List (String × Thm))
    (d d' : HolFnDef)
    (hdSurv : d ∈ (stripTaintedTheory tm thy obligations doneVCs).defs)
    (hd'In : d' ∈ thy.defs)
    (hCalls : d'.name ∈ termConstRefsChecked (thy.defs.map (·.name)) 1024 d.body) :
    d' ∈ (stripTaintedTheory tm thy obligations doneVCs).defs := by
  exact stripFromSeeds_closed_under_calls _ _ d d' hdSurv hd'In hCalls

/-! ### 3. Opaque-Export Non-Leakage (`termLeaksPrivateChecked` & `buildVerifiedInterface`) -/

/-- Fail-closed fuel exhaustion: `termLeaksPrivateChecked` returns `true` at fuel 0 so overly
    deep terms can never silently leak private helpers or hidden constructors. -/
theorem termLeaksPrivateChecked_fuel_zero (priv hidden : List String) (t : HolTerm) :
    termLeaksPrivateChecked 0 priv hidden t = true := rfl

theorem termLeaksPrivateChecked_private_const (fuel : Nat) (priv hidden : List String)
    (n : String) (ty : HolTy) (hPriv : n ∈ priv) :
    termLeaksPrivateChecked (fuel + 1) priv hidden (.const n ty) = true := by
  simp [termLeaksPrivateChecked, hPriv]

theorem termLeaksPrivateChecked_hidden_ctor (fuel : Nat) (priv hidden : List String)
    (adt cn : String) (es : List HolTerm) (ty : HolTy) (hHid : cn ∈ hidden) :
    termLeaksPrivateChecked (fuel + 1) priv hidden (.ctorApp adt cn es ty) = true := by
  simp [termLeaksPrivateChecked, hHid]

private theorem foldlM_except_prop_mem {α σ ε : Type}
    (step : σ -> α -> Except ε σ) (P : σ -> Prop) :
    ∀ (xs : List α) (s0 sFin : σ),
      P s0 ->
      (∀ s a s', a ∈ xs -> P s -> step s a = .ok s' -> P s') ->
      xs.foldlM step s0 = .ok sFin -> P sFin
  | [], s0, sFin, h0, _, hOk => by
    simp [List.foldlM, pure, Except.pure] at hOk
    subst hOk; exact h0
  | x :: xs, s0, sFin, h0, hPres, hOk => by
    simp only [List.foldlM, bind, Except.bind] at hOk
    cases hSt : step s0 x with
    | error _ => simp [hSt] at hOk
    | ok sMid =>
      simp only [hSt] at hOk
      exact foldlM_except_prop_mem step P xs sMid sFin
        (hPres s0 x sMid (List.Mem.head _) h0 hSt)
        (fun s a s' ha => hPres s a s' (List.Mem.tail _ ha))
        hOk

/-- Every exposed body comes from a public definition with a non-leaking
    body AND unfolding guard. Every exported contract is non-leaking and
    comes from a public function. Every exported theorem is a closed,
    qualified version of an actual non-leaking source theorem. -/
theorem buildVerifiedInterface_respects_opaque_exports
    (tm : TModule) (thy : HolTheory) (localPreconds : List FnPrecond)
    (userTheorems : List (String × Thm)) (iface : VerifiedInterface)
    (hOk : buildVerifiedInterface tm thy localPreconds userTheorems = .ok iface) :
    (∀ d ∈ iface.exposedDefs,
      ∃ f ∈ tm.functions, f.displayName ∈ tm.holPublicValues ∧
        d.name = s!"{tm.name}.{f.displayName}" ∧
        ∃ d0 ∈ thy.defs, d0.name = f.displayName ∧
          tm.leaksPrivate d0.body = false ∧ d0.precond?.any tm.leaksPrivate = false ∧
          renameHolConstsChecked 1024 tm.name (tm.functions.map (·.displayName)) d0.body = .ok d.body) ∧
    (∀ item ∈ iface.preconds,
      ∃ f ∈ tm.functions, f.name = item.1 ∧ f.displayName ∈ tm.holPublicValues ∧
        ∃ pc ∈ localPreconds, tm.leaksPrivate pc.prop = false ∧
          renameHolConstsChecked 1024 tm.name (tm.functions.map (·.displayName)) pc.prop = .ok item.2.prop) ∧
    (∀ item ∈ iface.theorems,
      item.2.hyps = [] ∧
      ∃ tname th, (tname, th) ∈ userTheorems ∧
        item.1 = s!"{tm.name}.{tname}" ∧ th.hyps = [] ∧ tm.leaksPrivate th.concl = false ∧
        Thm.qualifyModuleConsts tm.name tm.holPublicValues th = .ok item.2) := by
  unfold buildVerifiedInterface at hOk
  simp only [bind, Except.bind, pure, Except.pure] at hOk
  split at hOk
  · cases hOk
  next pairDefs hFoldDefs =>
    rcases pairDefs with ⟨expDefs, opqStubs⟩
    split at hOk
    · cases hOk
    next expPreconds hFoldPre =>
      cases hOk
      refine ⟨?_, ?_, ?_⟩
      · refine foldlM_except_prop_mem _ (fun st : List HolFnDef × List HolFnDef =>
          ∀ d ∈ st.1, ∃ f ∈ tm.functions, f.displayName ∈ tm.holPublicValues ∧
          d.name = s!"{tm.name}.{f.displayName}" ∧
          ∃ d0 ∈ thy.defs, d0.name = f.displayName ∧
          tm.leaksPrivate d0.body = false ∧ d0.precond?.any tm.leaksPrivate = false ∧
          renameHolConstsChecked 1024 tm.name (tm.functions.map (·.displayName)) d0.body = .ok d.body)
          tm.functions ([], []) (expDefs, opqStubs) (by simp) ?_ hFoldDefs
        intro ⟨eAcc, oAcc⟩ f nextDefs hfIn hAcc hStep
        dsimp only at hStep
        split at hStep
        · rename_i hExp
          split at hStep
          · cases hStep; exact hAcc
          next d0 hFind =>
            have hd := List.mem_of_find?_eq_some hFind
            have name : d0.name = f.displayName := eq_of_beq (by simpa using List.find?_some hFind)
            split at hStep
            · rename_i safe
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at safe
              split at hStep
              · contradiction
              next body rename =>
                repeat' first | split at hStep | contradiction
                all_goals
                  cases hStep
                  intro d hd'
                  rcases List.mem_append.mp hd' with old | new
                  · exact hAcc d old
                  rw [List.mem_singleton.mp new]
                  exact ⟨f, hfIn, mem_of_contains_true hExp, rfl, d0, hd, name, safe.1, safe.2, rename⟩
            · cases hStep; exact hAcc
        · cases hStep; exact hAcc
      · refine foldlM_except_prop_mem _ (fun st : List (String × FnPrecond) =>
          ∀ item ∈ st, ∃ f ∈ tm.functions, f.name = item.1 ∧ f.displayName ∈ tm.holPublicValues ∧
          ∃ pc ∈ localPreconds, tm.leaksPrivate pc.prop = false ∧
          renameHolConstsChecked 1024 tm.name (tm.functions.map (·.displayName)) pc.prop = .ok item.2.prop)
          localPreconds [] expPreconds (by simp) ?_ hFoldPre
        intro acc pc out hp hAcc hStep
        split at hStep
        · cases hStep; exact hAcc
        next f hFind =>
          split at hStep
          · rename_i hExp
            split at hStep
            · contradiction
            next safe =>
              split at hStep
              · contradiction
              next q rename =>
                cases hStep
                intro item hi
                rcases List.mem_append.mp hi with old | new
                · exact hAcc item old
                rw [List.mem_singleton.mp new]
                exact ⟨f, List.mem_of_find?_eq_some hFind, rfl, mem_of_contains_true hExp,
                  pc, hp, by simpa using safe, rename⟩
          · cases hStep; exact hAcc
      · intro item hMem
        rcases List.mem_filterMap.mp hMem with ⟨⟨tname, th⟩, hIn, hSome⟩
        split at hSome
        · rename_i hCond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hCond
          split at hSome
          next q hQual =>
            cases hSome
            refine ⟨?_, tname, th, hIn, rfl, hCond.1, hCond.2, hQual⟩
            unfold Thm.qualifyModuleConsts at hQual
            simp only [bind, Except.bind] at hQual
            repeat' first | split at hQual | contradiction
            cases hQual; rfl
          · contradiction
        · contradiction

/-- Discriminating regression witness for fail-closed `termLeaksPrivateChecked`:
    a depth-1025 term wrapping a hidden constructor `MkSecret` is treated as leaking (`true`),
    whereas the old `collectTermSymbols 1024` returned `([], [])` (fail-open `false`)! -/
def deepNegWrap : Nat -> HolTerm -> HolTerm
  | 0, t => t
  | n + 1, t => .neg (deepNegWrap n t)

theorem termLeaksPrivateChecked_blocks_depth_1025_hidden_ctor :
    termLeaksPrivateChecked 1024 [] ["MkSecret"]
      (deepNegWrap 1025 (.ctorApp "Secret" "MkSecret" [] (.adt "Secret" []))) = true := by
  have hGen : ∀ (k : Nat) (t : HolTerm),
      termLeaksPrivateChecked k [] ["MkSecret"] (deepNegWrap (k + 1) t) = true := by
    intro k
    induction k with
    | zero => intro t; rfl
    | succ k' ih => intro t; exact ih t
  exact hGen 1024 (.ctorApp "Secret" "MkSecret" [] (.adt "Secret" []))

/-! ### 4. Layer 1 (`core`) Completeness & Closed-Theorem Preservation -/

/-- Generalizing a theorem over its container identities leaves its hypotheses as they were. -/
theorem forAllIdentities_hyps {goal : HolTerm} {th closed : Thm}
    (h : forAllIdentities goal th = .ok closed) : closed.hyps = th.hyps := by
  unfold forAllIdentities at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · exact foldlM_except_prop_mem _ (fun t : Thm => t.hyps = th.hyps) _ th closed rfl
      (fun _ _ _ _ hAcc hStep => (Xylem.Core.Thm.forallIntro_hyps hStep).trans hAcc) h

theorem runIsarDecls_theorems_closed (tm : TModule) (proofFile : String) (thy : HolTheory)
    (obligations : List ProofObligation) (upstreamThms : List (String × Thm))
    (decls : List IsarDecl)
    (dVCs allThms uThms : List (String × Thm))
    (hOk : runIsarDecls tm proofFile thy obligations upstreamThms decls = .ok (dVCs, allThms, uThms)) :
    ∀ item ∈ allThms, item.2.hyps = [] := by
  unfold runIsarDecls at hOk
  refine foldlM_except_prop_mem _
    (fun (st : List (String × Thm) × List (String × Thm) × List (String × Thm)) =>
      ∀ item ∈ st.2.1, item.2.hyps = [])
    decls ([], [], []) (dVCs, allThms, uThms)
    (fun _ h => by cases h) ?_ hOk
  intro ⟨dv, dt, ut⟩ d ⟨dv', dt', ut'⟩ _ hAcc hStep
  cases d with
  | requiresDecl _ _ _ _ _ =>
    injection hStep with hP
    have h2 := (Prod.mk.inj (Prod.mk.inj hP).2).1; subst h2; exact hAcc
  | obligationDecl vcName pr ln =>
    dsimp only [bind, Except.bind] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · rename_i th _
          split at hStep
          · cases hStep
          · rename_i hNotBad
            injection hStep with hP
            have h2 := (Prod.mk.inj (Prod.mk.inj hP).2).1; subst h2
            have hHypsNil : th.hyps = [] := by
              cases hh : th.hyps with
              | nil => rfl
              | cons _ _ => simp [hh] at hNotBad
            intro item hMem
            rcases List.mem_append.mp hMem with hOld | hNew
            · exact hAcc item hOld
            · rw [List.mem_singleton.mp hNew]; exact hHypsNil
  | dischargeAllDecl tac ln =>
    dsimp only at hStep
    split at hStep
    · cases hStep
    refine foldlM_except_prop_mem _
      (fun (st : List (String × Thm) × List (String × Thm) × List (String × Thm)) =>
        ∀ item ∈ st.2.1, item.2.hyps = [])
      _ (dv, dt, ut) (dv', dt', ut') hAcc ?_ hStep
    intro ⟨dv1, dt1, ut1⟩ vc ⟨dv2, dt2, ut2⟩ _ hA1 hS1
    dsimp only [bind, Except.bind] at hS1
    split at hS1
    · injection hS1 with hP
      have h2 := (Prod.mk.inj (Prod.mk.inj hP).2).1; subst h2; exact hA1
    · split at hS1
      · rename_i th _
        split at hS1
        · cases hS1
        · rename_i hNotBad
          injection hS1 with hP
          have h2 := (Prod.mk.inj (Prod.mk.inj hP).2).1; subst h2
          have hHypsNil : th.hyps = [] := by
            cases hh : th.hyps with
            | nil => rfl
            | cons _ _ => simp [hh] at hNotBad
          intro item hMem
          rcases List.mem_append.mp hMem with hOld | hNew
          · exact hA1 item hOld
          · rw [List.mem_singleton.mp hNew]; exact hHypsNil
      · cases hS1
  | theoremDecl tname goal pr ln =>
    dsimp only [bind, Except.bind] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · rename_i th _
        split at hStep
        · cases hStep
        · rename_i hNotBad
          split at hStep
          · cases hStep
          rename_i closed hClosed
          injection hStep with hP
          have h2 := (Prod.mk.inj (Prod.mk.inj hP).2).1; subst h2
          have hHypsNil : closed.hyps = [] := by
            rw [forAllIdentities_hyps hClosed]
            cases hh : th.hyps with
            | nil => rfl
            | cons _ _ => simp [hh] at hNotBad
          intro item hMem
          rcases List.mem_append.mp hMem with hOld | hNew
          · exact hAcc item hOld
          · rw [List.mem_singleton.mp hNew]; exact hHypsNil

theorem runAutoDischargeVCs_preserves_closed (tm : TModule) (thy : HolTheory)
    (obligations : List ProofObligation) (autoDischarge : Bool)
    (dVCs0 thms0 dVCsFin thmsFin : List (String × Thm)) {summaries : List (String × Thm)}
    (hInit : ∀ item ∈ thms0, item.2.hyps = [])
    (hOk : runAutoDischargeVCs tm thy obligations autoDischarge (dVCs0, thms0) summaries = .ok (dVCsFin, thmsFin)) :
    ∀ item ∈ thmsFin, item.2.hyps = [] := by
  unfold runAutoDischargeVCs at hOk
  split at hOk
  · refine foldlM_except_prop_mem _
      (fun (st : List (String × Thm) × List (String × Thm)) =>
        ∀ item ∈ st.2, item.2.hyps = [])
      _ (dVCs0, thms0) (dVCsFin, thmsFin) hInit ?_ hOk
    intro ⟨dv1, dt1⟩ vc ⟨dv2, dt2⟩ _ hA1 hS1
    dsimp only at hS1
    split at hS1
    · injection hS1 with hP
      have h2 := (Prod.mk.inj hP).2; subst h2; exact hA1
    · split at hS1
      · rename_i th _
        split at hS1
        · rename_i hGood
          rcases Bool.and_eq_true_iff.mp hGood with ⟨hHypsEmpty, _⟩
          injection hS1 with hP
          have h2 := (Prod.mk.inj hP).2; subst h2
          have hHypsNil : th.hyps = [] := by
            cases hh : th.hyps with
            | nil => rfl
            | cons _ _ => simp [hh] at hHypsEmpty
          intro item hMem
          rcases List.mem_append.mp hMem with hOld | hNew
          · exact hA1 item hOld
          · rw [List.mem_singleton.mp hNew]; exact hHypsNil
        · injection hS1 with hP
          have h2 := (Prod.mk.inj hP).2; subst h2; exact hA1
      · injection hS1 with hP
        have h2 := (Prod.mk.inj hP).2; subst h2; exact hA1
  · injection hOk with hP
    have h2 := (Prod.mk.inj hP).2; subst h2; exact hInit

/-- Reusing the first export preserves the entire theory and all obligations, not just counts. -/
theorem exportWithPreconditions_eq (tm : TModule) (opts : HolExportOpts) (base : HolModuleExport)
    (pcs : List FnPrecond) (h : exportModuleToHolWithOpts tm [] opts = .ok base) :
    exportWithPreconditions tm opts base pcs = exportModuleToHolWithOpts tm pcs opts := by
  cases pcs with
  | nil => exact h.symm
  | cons => rfl

private theorem verifyModuleBody_theoremsProved_closed
    (tm : TModule) (proofFile? proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases autoDischarge : Bool)
    (rep : VerifiedModuleReport) (iface : VerifiedInterface)
    (hOk : verifyModuleBody tm proofFile? proofSrc? noTrapsInCore upstreamIfaces
      checkExplicitDecreases autoDischarge = .ok (rep, iface)) :
    ∀ item ∈ rep.theoremsProved, item.2.hyps = [] := by
  unfold verifyModuleBody at hOk
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk
  split at hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · split at hOk
        · cases hOk
        · injection hOk with hP
          have hR := (Prod.mk.inj hP).1; subst hR
          intro _ h; cases h
      · split at hOk
        · injection hOk with hP
          have hR := (Prod.mk.inj hP).1; subst hR
          intro _ h; cases h
        · split at hOk
          · split at hOk
            · split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · split at hOk
                  · cases hOk
                  · split at hOk
                    · split at hOk
                      · cases hOk
                      · rename_i stDecls hDecls
                        rcases stDecls with ⟨dVCs0, allThms0, uThms0⟩
                        have hThms0Closed := runIsarDecls_theorems_closed _ _ _ _ _ _ _ _ _ hDecls
                        split at hOk
                        · cases hOk
                        · rename_i stFin hAuto
                          rcases stFin with ⟨dVCsFin, finThms⟩
                          have hFinClosed := runAutoDischargeVCs_preserves_closed _ _ _ _ _ _ _ _ hThms0Closed hAuto
                          split at hOk
                          · split at hOk
                            · cases hOk
                            · split at hOk
                              · cases hOk
                              · injection hOk with hP
                                have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                          · split at hOk
                            · cases hOk
                            · injection hOk with hP
                              have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                    · cases hOk
            · split at hOk
              · cases hOk
              · split at hOk
                · split at hOk
                  · cases hOk
                  · rename_i stDecls hDecls
                    rcases stDecls with ⟨dVCs0, allThms0, uThms0⟩
                    have hThms0Closed := runIsarDecls_theorems_closed _ _ _ _ _ _ _ _ _ hDecls
                    split at hOk
                    · cases hOk
                    · rename_i stFin hAuto
                      rcases stFin with ⟨dVCsFin, finThms⟩
                      have hFinClosed := runAutoDischargeVCs_preserves_closed _ _ _ _ _ _ _ _ hThms0Closed hAuto
                      split at hOk
                      · split at hOk
                        · cases hOk
                        · split at hOk
                          · cases hOk
                          · injection hOk with hP
                            have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                      · split at hOk
                        · cases hOk
                        · injection hOk with hP
                          have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                · cases hOk
          · cases hOk
  · split at hOk
    · split at hOk
      · cases hOk
      · injection hOk with hP
        have hR := (Prod.mk.inj hP).1; subst hR
        intro _ h; cases h
    · split at hOk
      · injection hOk with hP
        have hR := (Prod.mk.inj hP).1; subst hR
        intro _ h; cases h
      · split at hOk
        · split at hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · split at hOk
                · cases hOk
                · split at hOk
                  · split at hOk
                    · cases hOk
                    · rename_i stDecls hDecls
                      rcases stDecls with ⟨dVCs0, allThms0, uThms0⟩
                      have hThms0Closed := runIsarDecls_theorems_closed _ _ _ _ _ _ _ _ _ hDecls
                      split at hOk
                      · cases hOk
                      · rename_i stFin hAuto
                        rcases stFin with ⟨dVCsFin, finThms⟩
                        have hFinClosed := runAutoDischargeVCs_preserves_closed _ _ _ _ _ _ _ _ hThms0Closed hAuto
                        split at hOk
                        · split at hOk
                          · cases hOk
                          · split at hOk
                            · cases hOk
                            · injection hOk with hP
                              have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                        · split at hOk
                          · cases hOk
                          · injection hOk with hP
                            have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                  · cases hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · split at hOk
                · cases hOk
                · rename_i stDecls hDecls
                  rcases stDecls with ⟨dVCs0, allThms0, uThms0⟩
                  have hThms0Closed := runIsarDecls_theorems_closed _ _ _ _ _ _ _ _ _ hDecls
                  split at hOk
                  · cases hOk
                  · rename_i stFin hAuto
                    rcases stFin with ⟨dVCsFin, finThms⟩
                    have hFinClosed := runAutoDischargeVCs_preserves_closed _ _ _ _ _ _ _ _ hThms0Closed hAuto
                    split at hOk
                    · split at hOk
                      · cases hOk
                      · split at hOk
                        · cases hOk
                        · injection hOk with hP
                          have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
                    · split at hOk
                      · cases hOk
                      · injection hOk with hP
                        have hR := (Prod.mk.inj hP).1; subst hR; exact hFinClosed
              · cases hOk
        · cases hOk

/-- Whenever `verifyModuleWithInterface` returns `.ok (rep, iface)`, EVERY theorem recorded in
    `rep.theoremsProved` is completely closed (`th.hyps = []`). -/
theorem verifyModuleWithInterface_theoremsProved_closed
    (tm : TModule) (proofFile? proofSrc? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases autoDischarge : Bool)
    (rep : VerifiedModuleReport) (iface : VerifiedInterface)
    (hOk : verifyModuleWithInterface tm proofFile? proofSrc? noTrapsInCore upstreamIfaces
      checkExplicitDecreases autoDischarge = .ok (rep, iface)) :
    ∀ item ∈ rep.theoremsProved, item.2.hyps = [] := by
  unfold verifyModuleWithInterface at hOk
  split at hOk
  · cases hOk
  · exact verifyModuleBody_theoremsProved_closed _ _ _ _ _ _ _ rep iface hOk

private theorem verifyModuleBody_core_rejects_undischarged_vc
    (tm : TModule) (proofFile? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases : Bool)
    (exp : HolModuleExport)
    (hCore : tm.layer = .core)
    (hExp : exportModuleToHolWithOpts tm []
      { emitTrapVcs := noTrapsInCore
      , emitDecreasesVcs := noTrapsInCore
      , upstreamPreconds := activePreconds noTrapsInCore upstreamIfaces
      , upstreamVerifiedFns := upstreamIfaces.flatMap (·.exportedFns)
      , upstreamMakers := upstreamIfaces.flatMap (·.containerMakers) } = .ok exp)
    (hNonEmpty : exp.obligations ≠ []) :
    ∃ err,
      verifyModuleBody tm proofFile? none noTrapsInCore upstreamIfaces
        checkExplicitDecreases false = .error err := by
  have hCF : (Layer.core == Layer.format) = false := rfl
  have hCS : (Layer.core == Layer.shell) = false := rfl
  have hCI : (Layer.core == Layer.ffi) = false := rfl
  have hCC : (Layer.core == Layer.core) = true := rfl
  have hRetryNil : ∀ exp : HolModuleExport, ∀ t o ds th, exp.forProofs t o [] [] ds th = exp := by
    intro e t o ds th; simp [HolModuleExport.forProofs, HolModuleExport.retryDescent]
  have hValNil : ∀ f b, validateIsarPreconds tm f b [] = .ok [] := fun _ _ => rfl
  have hRunNil : ∀ f th obs ups, runIsarDecls tm f th obs ups [] = .ok ([], [], []) := fun _ _ _ _ => rfl
  have hAutoF : ∀ th obs init sums, runAutoDischargeVCs tm th obs false init sums = .ok init := by
    intro th obs init sums; unfold runAutoDischargeVCs; simp
  unfold verifyModuleBody
  rw [hCore]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    hCF, hCS, hCI, hCC, Option.isSome_none, Option.isNone_none,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.filter_nil, exportWithPreconditions, List.isEmpty_nil, hExp, hValNil, hRetryNil, Bool.and_false, Bool.not_false, Bool.true_or, withEarlyTermination, hRunNil, hAutoF]
  cases hObs : exp.obligations with
  | nil => exact absurd hObs hNonEmpty
  | cons vc rest =>
    simp only [List.find?_cons, List.any_nil, Bool.not_false]
    exact ⟨_, rfl⟩

/-- **Layer 1 (`core`) Completeness:** A `core` module with at least one generated proof
    obligation and neither a proof file nor `autoDischarge = true` is ALWAYS rejected by
    `verifyModuleWithInterface` — no Layer 1 `core` VC can ever be silently dropped. -/
theorem verifyModuleWithInterface_core_rejects_undischarged_vc
    (tm : TModule) (proofFile? : Option String) (noTrapsInCore : Bool)
    (upstreamIfaces : List VerifiedInterface) (checkExplicitDecreases : Bool)
    (exp : HolModuleExport)
    (hCore : tm.layer = .core)
    (hExp : exportModuleToHolWithOpts tm []
      { emitTrapVcs := noTrapsInCore
      , emitDecreasesVcs := noTrapsInCore
      , upstreamPreconds := activePreconds noTrapsInCore upstreamIfaces
      , upstreamVerifiedFns := upstreamIfaces.flatMap (·.exportedFns)
      , upstreamMakers := upstreamIfaces.flatMap (·.containerMakers) } = .ok exp)
    (hNonEmpty : exp.obligations ≠ []) :
    ∃ err,
      verifyModuleWithInterface tm proofFile? none noTrapsInCore upstreamIfaces
        checkExplicitDecreases false = .error err := by
  unfold verifyModuleWithInterface
  split
  · exact ⟨_, rfl⟩
  · exact verifyModuleBody_core_rejects_undischarged_vc _ _ _ _ _ exp hCore hExp hNonEmpty

/-- **No unproven library calls:** under `no_traps_in_core`, a `core` module that mentions an imported
    function not proven free of traps is ALWAYS rejected. -/
theorem verifyModuleWithInterface_rejects_unproven_import
    (tm : TModule) (proofFile? proofSrc? : Option String) (upstreamIfaces : List VerifiedInterface)
    (checkExplicitDecreases autoDischarge : Bool) (f : TFn) (m : String × Span)
    (hCore : tm.layer = .core) (hMem : f ∈ tm.functions)
    (hMention : f.firstMention? ((upstreamFailures upstreamIfaces (·.proven)).map Prod.fst) = some m) :
    ∃ err,
      verifyModuleWithInterface tm proofFile? proofSrc? true upstreamIfaces
        checkExplicitDecreases autoDischarge = .error err := by
  have hFound : ∃ m', tm.functions.findSome?
      (fun f => f.firstMention? ((upstreamFailures upstreamIfaces (·.proven)).map Prod.fst)) = some m' :=
    Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr ⟨f, hMem, by simp [hMention]⟩)
  rcases hFound with ⟨⟨callee, sp⟩, hFound⟩
  have hNe : (tm.layer != .core) = false := by rw [hCore]; rfl
  unfold verifyModuleWithInterface checkStrictCalls
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNe, hFound]
  exact ⟨_, rfl⟩

end Xylem.Proofs.Core.Isar
