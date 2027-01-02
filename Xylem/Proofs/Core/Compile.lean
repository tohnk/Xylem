import Xylem.Core.Compile
import Xylem.Proofs.Core.Isar

namespace Xylem.Proofs.Core.Compile

open Xylem.Core

/-!
Extrinsic Lean 4 verification theorems for Layer 1 (`Xylem.Core.Compile`):
1. `exportModulesToHol_forbids_omitted_upstream_core`: multi-module HOL export fails closed
   if any non-target upstream module is Layer 1 (`core`) (enforces `SEAM-S1-2`).
2. `stripProofComments` / `extractProofHeaderName`: block comments (`proof{-c-}Math`),
   nested block comments, and leading line comments never glue tokens or misparse headers (`C2-S1-7`).
3. `verifyProjectModules` fail-closed DAG verification: every typecheck error propagates,
   every module in the topological DAG is verified in exact order (`reps.length = tms.length`,
   `reps.map (·.moduleName) = tms.map (·.name)`), and zero modules are silently skipped.
Zero `sorry`, zero `admit`, zero custom axioms.
-/

/-! ### 1. Multi-Module HOL Export Fail-Closed Upstream `core` Guard (`SEAM-S1-2`) -/

theorem exportModulesToHol_empty_fails (sources : List (String × String))
    (hEmpty : typeCheckModules sources = .ok []) :
    ∃ err, exportModulesToHol sources = .error err := by
  unfold exportModulesToHol
  simp only [bind, Except.bind, hEmpty, List.getLast?_nil, throw, throwThe, MonadExceptOf.throw]
  exact ⟨_, rfl⟩

/-- Multi-module HOL export ALWAYS fails closed whenever any upstream (non-last) module in
    the topological DAG is a Layer 1 `core` module, preventing silent omission of mandatory VCs. -/
theorem exportModulesToHol_forbids_omitted_upstream_core (sources : List (String × String))
    (tms : List TModule) (tm : TModule) (upCore : TModule)
    (hTC : typeCheckModules sources = .ok tms)
    (hLast : tms.getLast? = some tm)
    (hUpIn : upCore ∈ tms.dropLast)
    (hUpCore : upCore.layer = .core) :
    ∃ err, exportModulesToHol sources = .error err := by
  unfold exportModulesToHol
  simp only [bind, Except.bind, hTC, hLast]
  have hMemFilt : upCore ∈ tms.dropLast.filter (fun m => m.layer == .core) := by
    refine List.mem_filter.mpr ⟨hUpIn, ?_⟩
    rw [hUpCore]; rfl
  have hNotEmpty : (!(tms.dropLast.filter (fun m => m.layer == .core)).isEmpty) = true := by
    cases hF : tms.dropLast.filter (fun m => m.layer == .core) with
    | nil => rw [hF] at hMemFilt; cases hMemFilt
    | cons _ _ => rfl
  simp only [hNotEmpty, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
  exact ⟨_, rfl⟩

/-! ### 2. Proof Comment Stripping & Header Extraction (`C2-S1-7`) -/

theorem extractProofHeaderName_block_comment_no_glue :
    extractProofHeaderName "proof{-c-}Math\ntheorem t : True by arith\n" = some "Math" := by
  decide

theorem extractProofHeaderName_nested_block_comment :
    extractProofHeaderName "{- outer {- inner -} -}proof Foo.Bar\n" = some "Foo.Bar" := by
  decide

theorem extractProofHeaderName_line_comment :
    extractProofHeaderName "-- leading comment\nproof Math\n" = some "Math" := by
  decide

theorem extractProofHeaderName_missing_header :
    extractProofHeaderName "-- only comments\n{- block -}\n" = none := by
  decide

/-- The header index cannot change the proof text (or path) chosen for any module,
    even with conflicting headers, duplicate files or comments before a header. -/
theorem resolve_indexProofs (ps : List (String × String × String)) (tm : TModule) :
    (indexProofs ps).resolve tm = proofFor? ps tm := by
  have first (xs : List (String × String × String)) :
      xs.lookup tm.file = (xs.find? (fun (xy, _, _) => xy == tm.file)).map Prod.snd := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨xy, pf, src⟩
      by_cases h : xy = tm.file
      · simp [h]
      · have neq : (tm.file == xy) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
        simp [List.lookup, neq, h, ih]
  have fallback (xs : List (String × String × String)) :
      (indexProofs xs).headers.lookup tm.name = xs.findSome? (fun (_, pf, src) =>
        match extractProofHeaderName src with
        | some hdr => if hdr == tm.name then some (pf, src) else none
        | none => none) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨xy, pf, src⟩
      cases h : extractProofHeaderName src with
      | none => simpa [indexProofs, h] using ih
      | some hdr =>
        by_cases hn : hdr = tm.name
        · simp [indexProofs, h, hn]
        · have neq : (tm.name == hdr) = false := beq_eq_false_iff_ne.mpr (Ne.symm hn)
          simpa [indexProofs, h, hn, List.lookup, neq] using ih
  unfold ProjectProofs.resolve proofFor?
  rw [fallback, show (indexProofs ps).siblings = ps from rfl, first]
  cases ps.find? (fun (xy, _, _) => xy == tm.file) <;> rfl

/-- The imported trap verdict, callback verdict and blockers of each exported name
    survive projection, even if its blocker originates in a private helper. -/
theorem forExports_preserves_verdict (st : TrapStatus) (ns : List String) (n : String) (h : n ∈ ns) :
    (n ∈ (st.forExports ns).proven ↔ n ∈ st.proven) ∧
    (n ∈ (st.forExports ns).survivesAny ↔ n ∈ st.survivesAny) ∧
    (∀ b, (n, b) ∈ (st.forExports ns).unproven ↔ (n, b) ∈ st.unproven) := by
  simp [TrapStatus.forExports, h]

/-! ### Ordered upstream dependencies -/

private theorem selected_facts (use : ProofUse) (env : List VerifiedInterface) :
    (env.map use.select).flatMap VerifiedInterface.theorems =
      (env.flatMap VerifiedInterface.theorems).filter use.keep := by
  rw [List.flatMap_map, List.filter_flatMap]
  rfl

/-- For every potential named reference the proof lexer reports, first-match
    lookup is unchanged, including shadowing by locals and unsuccessful lookup. -/
theorem select_preserves_lookup (use : ProofUse) (env : List VerifiedInterface)
    (prior : List (String × Thm)) (n : String) (h : use.explicit.all (·.contains n)) :
    (prior ++ (env.map use.select).flatMap VerifiedInterface.theorems).find? (·.1 == n) =
    (prior ++ env.flatMap VerifiedInterface.theorems).find? (·.1 == n) := by
  rw [List.find?_append, List.find?_append, selected_facts, List.find?_filter]
  have eq : (fun a : String × Thm => decide (use.keep a = true ∧ (a.1 == n) = true)) =
      (fun a => a.1 == n) := by
    funext a
    simp at h
    by_cases ha : a.1 = n <;> simp [ProofUse.keep, ha, h]
  rw [eq]

/-- For *any* generated obligation, not just previously successful searches,
    the automatic prover receives exactly the same ordered list of rules. -/
theorem select_preserves_proveRange (use : ProofUse) (h : use.automatic)
    (env : List VerifiedInterface) (prior : List (String × Thm)) (thy : HolTheory) (goal : HolTerm) :
    HolSteps.proveRange thy (prior ++ (env.map use.select).flatMap VerifiedInterface.theorems) goal =
    HolSteps.proveRange thy (prior ++ env.flatMap VerifiedInterface.theorems) goal := by
  have eq (ns : List String) :
      (fun x => if use.keep x then HolSteps.rangeRule? ns x else none) = HolSteps.rangeRule? ns := by
    funext x
    cases hr : HolSteps.rangeTrigger? x.2 with
    | none => simp [HolSteps.rangeRule?, hr, bind]
    | some => simp [ProofUse.keep, h, hr]
  simp only [HolSteps.proveRange, selected_facts, List.filterMap_append, List.filterMap_filter, eq]

/-- Selecting equations keeps both the first hit and the first miss. In
    particular, a local name wins even if an import has the same spelling. -/
private theorem keep_lookup (use : ProofUse) (prior defs : List HolFnDef)
    (n : String) (h : use.readsDef n) :
    (prior ++ defs.filter (fun d => use.readsDef d.name)).find? (·.name == n) =
    (prior ++ defs).find? (·.name == n) := by
  rw [List.find?_append, List.find?_append, List.find?_filter]
  have eq : (fun d : HolFnDef => decide (use.readsDef d.name = true ∧ (d.name == n) = true)) =
      (fun d => d.name == n) := by
    funext d
    by_cases hd : d.name = n <;> simp [hd, h]
  rw [eq]

/-- Preserve the *different* theories used by the parser and by the
    kernel. No opaque signature becomes an equation. -/
theorem select_preserves_findDef (use : ProofUse) (env : List VerifiedInterface)
    (thy : HolTheory) (n : String) (h : use.readsDef n) :
    let full := env.flatMap VerifiedInterface.exposedDefs
    let selected := (env.map use.select).flatMap VerifiedInterface.exposedDefs
    ({thy with defs := thy.defs ++ selected} : HolTheory).findDef n =
      ({thy with defs := thy.defs ++ full} : HolTheory).findDef n ∧
    ({thy with defs := thy.defs ++ selected ++ (env.map use.select).flatMap VerifiedInterface.opaqueSigStubs} : HolTheory).findDef n =
      ({thy with defs := thy.defs ++ full ++ env.flatMap VerifiedInterface.opaqueSigStubs} : HolTheory).findDef n := by
  have eq : (env.map use.select).flatMap VerifiedInterface.exposedDefs =
      (env.flatMap VerifiedInterface.exposedDefs).filter (fun d => use.readsDef d.name) := by
    rw [List.flatMap_map, List.filter_flatMap]; rfl
  have op : (env.map use.select).flatMap VerifiedInterface.opaqueSigStubs =
      (env.flatMap VerifiedInterface.opaqueSigStubs).filter (fun d => use.readsDef d.name) := by
    rw [List.flatMap_map, List.filter_flatMap]; rfl
  simp only [HolTheory.findDef, eq, op, List.append_assoc, ← List.filter_append]
  exact ⟨keep_lookup use _ _ _ h, keep_lookup use _ _ _ h⟩

/-- A name used by a tactic or a candidate base of a projected identifier.
    Unknown lexing results must preserve all lookups. -/
theorem readsDef_of_reference (use : ProofUse) (id n : String)
    (ref : use.explicit.all (·.contains id)) (hit : id = n ∨ id.startsWith (n ++ ".")) :
    use.readsDef n := by
  unfold ProofUse.readsDef
  rw [Bool.or_eq_true]; left
  cases hu : use.explicit with
  | none => rfl
  | some names =>
    simp [hu] at ref
    exact List.any_eq_true.mpr ⟨id, ref, by simpa using hit⟩

/-- Whatever the strict goal, selection keeps every definition that the
    automatic range pass may unfold, even without a proof file. -/
theorem readsDef_of_range (use : ProofUse) (auto : use.automatic) (goal : HolTerm) (n : String)
    (h : n ∈ (termConstRefsChecked [] 128 goal).filter HolSteps.rangeDefinition) : use.readsDef n := by
  simp [ProofUse.readsDef, auto, (List.mem_filter.mp h).2]

/-- Sufficient condition for reusing a successful node in an aligned prefix.
    Equality is structural, not equality of theorem names, hashes or printed
    formulas. This does not assume either run succeeds. -/
theorem verifyWithPolicy_same_inputs (p : ModulePolicy) (tm : TModule)
    (before after : List VerifiedInterface) (changes : List (VerifiedInterface × VerifiedInterface))
    (len : before.length = after.length)
    (cover : ∀ x ∈ before.zip after, x.1 = x.2 ∨ x ∈ changes)
    (same : ∀ x ∈ changes, (p.proofUse tm).select x.1 = (p.proofUse tm).select x.2) :
    verifyWithPolicy p before tm = verifyWithPolicy p after tm := by
  let use := p.proofUse tm
  have eq : before.map use.select = after.map use.select := by
    induction before generalizing after with
    | nil => cases after <;> first | rfl | contradiction
    | cons a as ih =>
      cases after with
      | nil => contradiction
      | cons b bs =>
        rw [List.zip_cons_cons] at cover
        have head : use.select a = use.select b := by
          rcases cover (a,b) (by simp) with h | h
          · exact congrArg use.select h
          · exact same _ h
        rw [List.map_cons, List.map_cons, head, ih bs (Nat.succ.inj len) (fun x hx => cover x (.tail _ hx))]
  exact congrArg (fun xs => verifySelected p xs tm) eq

/-! ### 3. Multi-Module Project Verification DAG Completeness & Fail-Closedness -/

theorem verifyProjectModules_fail_closed_typecheck (sources : List (String × String))
    (proofs : List (String × String × String)) (noTrapsInCore : Bool)
    (explicitFiles : List String) (err : CompileError)
    (hErr : typeCheckModules sources = .error err) :
    ∃ msg, verifyProjectModules sources proofs noTrapsInCore explicitFiles = .error msg := by
  unfold verifyProjectModules
  simp only [bind, Except.bind, hErr]
  exact ⟨_, rfl⟩

private theorem foldlM_verify_names
    (step : (List VerifiedModuleReport × List VerifiedInterface) -> TModule ->
      Except String (List VerifiedModuleReport × List VerifiedInterface))
    (hStep : ∀ acc tm reps' ifaces',
      step acc tm = .ok (reps', ifaces') ->
      reps'.map (·.moduleName) = acc.1.map (·.moduleName) ++ [tm.name]) :
    ∀ (tms : List TModule) (init fin : List VerifiedModuleReport × List VerifiedInterface),
      tms.foldlM step init = .ok fin ->
      fin.1.map (·.moduleName) = init.1.map (·.moduleName) ++ tms.map (·.name)
  | [], init, fin, hOk => by
    simp [List.foldlM, pure, Except.pure] at hOk
    subst hOk; simp
  | tm :: rest, init, fin, hOk => by
    simp only [List.foldlM, bind, Except.bind] at hOk
    cases h1 : step init tm with
    | error _ => simp [h1] at hOk
    | ok mid =>
      simp only [h1] at hOk
      rcases mid with ⟨mReps, mIfaces⟩
      have hSub := foldlM_verify_names step hStep rest (mReps, mIfaces) fin hOk
      have hOne := hStep init tm mReps mIfaces h1
      rw [hSub, hOne]
      simp [List.append_assoc]

/-- **DAG Verification Completeness:** Whenever `verifyProjectModules` succeeds on a
    typechecked project `tms`, EVERY module in `tms` was verified in exact topological order
    (`reps.map (·.moduleName) = tms.map (·.name)` and `reps.length = tms.length`) — no module
    is ever silently dropped. -/
theorem verifyProjectModules_verifies_every_module (sources : List (String × String))
    (proofs : List (String × String × String)) (noTrapsInCore : Bool)
    (explicitFiles : List String) (tms : List TModule) (reps : List VerifiedModuleReport)
    (hTC : typeCheckModules sources = .ok tms)
    (hOk : verifyProjectModules sources proofs noTrapsInCore explicitFiles = .ok reps) :
    reps.map (·.moduleName) = tms.map (·.name) ∧ reps.length = tms.length := by
  unfold verifyProjectModules at hOk
  simp only [bind, Except.bind, pure, Except.pure, hTC, verifyTypedProject] at hOk
  split at hOk
  · cases hOk
  · rename_i fin hFold
    rcases fin with ⟨finReps, finIfaces⟩
    simp only [Except.ok.injEq] at hOk
    subst hOk
    have hModName : ∀ (tm : TModule) (pf? psrc? : Option String) (nt : Bool)
        (ifaces : List VerifiedInterface) (chk auto : Bool)
        (rep : VerifiedModuleReport) (iface : VerifiedInterface),
        verifyModuleWithInterface tm pf? psrc? nt ifaces chk auto = .ok (rep, iface) ->
        rep.moduleName = tm.name := by
      intro tm pf? psrc? nt ifaces chk auto rep iface hV
      unfold verifyModuleWithInterface at hV
      split at hV
      · cases hV
      unfold verifyModuleBody at hV
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hV
      repeat (any_goals first | rfl | cases hV | split at hV)
    have hStepName : ∀ (policy : ModulePolicy) (ifaces : List VerifiedInterface) (tm : TModule)
        (rep : VerifiedModuleReport) (iface : VerifiedInterface),
        verifyWithPolicy policy ifaces tm = .ok (rep, iface) ->
        rep.moduleName = tm.name := by
      intro policy ifaces tm rep iface hV
      unfold verifyWithPolicy verifySelected at hV
      simp only [bind, Except.bind, pure, Except.pure] at hV
      split at hV
      · cases hV
      · rename_i res hBody
        rcases res with ⟨rep', iface'⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at hV
        rw [← hV.1]
        exact hModName tm _ _ _ _ _ _ rep' iface' hBody
    have hNames := foldlM_verify_names _
      (by
        intro ⟨accReps, accIfaces⟩ tm reps' ifaces' hSt
        dsimp only at hSt
        split at hSt
        · cases hSt
        · rename_i rep iface hV
          simp only [Except.ok.injEq] at hSt
          rcases Prod.mk.inj hSt with ⟨h1, _⟩
          subst h1
          simp [hStepName _ _ tm rep iface hV])
      tms ([], []) (finReps, finIfaces) hFold
    simp at hNames
    refine ⟨hNames, ?_⟩
    have hLen := congrArg List.length hNames
    simpa using hLen

/-- With a proof file anywhere in the graph, or strict mode enabled, compilation cannot
    pass the frontend when standalone project verification failed. -/
theorem checkProject_rejects_failed_verification (sources : List (String × String))
    (proofs : List (String × String × String)) (strict : Bool) (files : List String) (msg : String)
    (gate : (strict || !proofs.isEmpty) = true)
    (failed : verifyProjectModules sources proofs strict files = .error msg) :
    checkProject sources proofs strict files = .error msg := by
  unfold checkProject verifyProjectModules at *
  cases h : typeCheckModules sources with
  | error e => simp [h, Except.mapError, bind, Except.bind] at failed ⊢; exact failed
  | ok tms => simp [h, gate, Except.mapError, bind, Except.bind] at failed ⊢; rw [failed]

end Xylem.Proofs.Core.Compile
