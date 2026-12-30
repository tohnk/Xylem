import Xylem.Core.ModuleGraph
import Xylem.Proofs.Core.Layer

namespace Xylem.Core

/-!
Extrinsic Lean 4 soundness proofs for the 4-layer module graph validator & topological sorter
(`Xylem/Core/ModuleGraph.lean`).
-/

theorem checkDeclsForLayer_sound {file : String} {m : Module} {decls : List Decl}
    (h : checkDeclsForLayer file m decls = .ok ()) :
    ∀ d ∈ decls, checkDeclForLayer file m d = .ok () := by
  induction decls with
  | nil =>
    intro d hd
    cases hd
  | cons d0 rest ih =>
    simp only [checkDeclsForLayer, bind, Except.bind] at h
    cases h0 : checkDeclForLayer file m d0 with
    | error e => simp [h0] at h
    | ok u =>
      simp [h0] at h
      intro d hd
      cases hd with
      | head => exact h0
      | tail _ hmem => exact ih h d hmem

theorem checkLayerConstructs_decls_ok {file : String} {m : Module}
    (h : checkLayerConstructs file m = .ok ()) :
    ∀ d ∈ m.decls, checkDeclForLayer file m d = .ok () := by
  unfold checkLayerConstructs at h
  cases hlay : m.layer == .ffi <;> simp [hlay] at h
  · exact checkDeclsForLayer_sound h
  · cases himp : m.imports with
    | nil =>
      simp [himp] at h
      exact checkDeclsForLayer_sound h
    | cons imp rest =>
      simp [himp] at h

theorem checkLayerConstructs_ffi_no_imports {file : String} {m : Module}
    (h : checkLayerConstructs file m = .ok ()) (hffi : m.layer = .ffi) :
    m.imports = [] := by
  unfold checkLayerConstructs at h
  rw [hffi] at h
  cases himp : m.imports with
  | nil => rfl
  | cons imp rest =>
    simp [himp] at h

theorem checkFfiSignature_requires_valid_cSymbol {file : String} {flatRecs : List String} {fd : ForeignDecl}
    (h : checkFfiSignature file flatRecs fd = .ok ()) :
    isValidCSymbol fd.cSymbol = true := by
  unfold checkFfiSignature at h
  cases hv : isValidCSymbol fd.cSymbol with
  | true => rfl
  | false => simp [hv] at h

theorem checkLayerConstructs_ffi_only_foreign_or_flat_record {file : String} {m : Module}
    (h : checkLayerConstructs file m = .ok ()) (hffi : m.layer = .ffi) :
    ∀ d ∈ m.decls,
      (∃ fd, d = .foreignDecl fd ∧ checkFfiSignature file (collectFfiFlatRecordNames m) fd = .ok ()) ∨
      (∃ rd, d = .recordDecl rd ∧ checkFfiFlatRecord file m (collectFfiFlatRecordNames m) rd = .ok ()) := by
  intro d hd
  have hdecl := checkLayerConstructs_decls_ok h d hd
  unfold checkDeclForLayer at hdecl
  rw [hffi] at hdecl
  cases d with
  | foreignDecl fd =>
    simp [Layer.allowsForeign] at hdecl
    exact Or.inl ⟨fd, rfl, hdecl⟩
  | recordDecl rd =>
    simp at hdecl
    exact Or.inr ⟨rd, rfl, hdecl⟩
  | fn _ | sig _ | dataDecl _ => simp at hdecl

theorem checkLayerConstructs_partial_only_shell {file : String} {m : Module} {f : FnDecl}
    (h : checkLayerConstructs file m = .ok ()) (hf : .fn f ∈ m.decls)
    (hpart : f.isPartial = true) :
    m.layer = .shell ∧ f.decreases = none := by
  have hdecl := checkLayerConstructs_decls_ok h (.fn f) hf
  unfold checkDeclForLayer at hdecl
  cases hlay : m.layer with
  | core | format | ffi =>
    simp [hlay, hpart, Layer.allowsLinearIoAndPartial] at hdecl
  | shell =>
    simp [hlay, hpart, Layer.allowsLinearIoAndPartial] at hdecl
    cases hdec : f.decreases with
    | none => exact ⟨rfl, rfl⟩
    | some e => simp [hdec] at hdecl

theorem checkLayerConstructs_foreign_only_ffi {file : String} {m : Module} {fd : ForeignDecl}
    (h : checkLayerConstructs file m = .ok ()) (hfd : .foreignDecl fd ∈ m.decls) :
    m.layer = .ffi := by
  have hdecl := checkLayerConstructs_decls_ok h (.foreignDecl fd) hfd
  unfold checkDeclForLayer at hdecl
  cases hlay : m.layer with
  | ffi => rfl
  | core | format | shell =>
    simp [hlay, Layer.allowsForeign] at hdecl

theorem checkNoDupAndConstructs_constructs {seen : List String} {mods : List (String × Module)}
    (h : checkNoDupAndConstructs seen mods = .ok ()) :
    ∀ fm ∈ mods, checkLayerConstructs fm.1 fm.2 = .ok () := by
  induction mods generalizing seen with
  | nil =>
    intro fm hmem
    cases hmem
  | cons fm0 rest ih =>
    rcases fm0 with ⟨file, m⟩
    unfold checkNoDupAndConstructs at h
    by_cases hseen : m.name ∈ seen
    · simp [hseen] at h
    · simp only [List.contains_iff_mem, hseen, ↓reduceIte] at h
      cases hchk : checkLayerConstructs file m with
      | error e => simp [hchk] at h
      | ok u =>
        simp only [hchk] at h
        intro fm hmem
        cases hmem with
        | head => exact hchk
        | tail _ hrest => exact ih h fm hrest

theorem checkNoDupAndConstructs_nodup {seen : List String} {mods : List (String × Module)}
    (h : checkNoDupAndConstructs seen mods = .ok ()) :
    (mods.map (fun fm => fm.2.name)).Nodup ∧
      ∀ name ∈ mods.map (fun fm => fm.2.name), name ∉ seen := by
  induction mods generalizing seen with
  | nil =>
    simp
  | cons fm0 rest ih =>
    rcases fm0 with ⟨file, m⟩
    unfold checkNoDupAndConstructs at h
    by_cases hseen : m.name ∈ seen
    · simp [hseen] at h
    · simp only [List.contains_iff_mem, hseen, ↓reduceIte] at h
      cases hchk : checkLayerConstructs file m with
      | error e => simp [hchk] at h
      | ok u =>
        simp only [hchk] at h
        have ⟨hnd, hdisj⟩ := ih h
        have hmNotRest : m.name ∉ rest.map (fun fm => fm.2.name) := by
          intro hin
          exact hdisj m.name hin (List.Mem.head _)
        refine ⟨List.nodup_cons.mpr ⟨hmNotRest, hnd⟩, ?_⟩
        intro name hmem
        cases hmem with
        | head => exact hseen
        | tail _ htail =>
          have hns := hdisj name htail
          intro hin
          exact hns (List.Mem.tail _ hin)

theorem checkModuleImports_sound {allMods : List (String × Module)} {file : String} {m : Module}
    {seenAliases : List String} {imps : List ImportDecl}
    (h : checkModuleImports allMods file m seenAliases imps = .ok ()) :
    ∀ imp ∈ imps, importLayers allMods imp.moduleName ≠ [] ∧
      ∀ l ∈ importLayers allMods imp.moduleName, Layer.canImport m.layer l = true := by
  induction imps generalizing seenAliases with
  | nil =>
    intro imp hin; cases hin
  | cons imp0 rest ih =>
    unfold checkModuleImports at h
    by_cases halias : imp0.aliasName ∈ seenAliases
    · simp [halias] at h
    · simp only [List.contains_iff_mem, halias, ↓reduceIte] at h
      cases hl : importLayers allMods imp0.moduleName with
      | nil => simp [hl] at h
      | cons l0 ls =>
        simp only [hl] at h
        cases hbad : (l0 :: ls).find? (fun l => !Layer.canImport m.layer l) with
        | some l => simp [hbad] at h
        | none =>
          simp only [hbad] at h
          intro imp hin
          cases hin with
          | head =>
            rw [hl]
            exact ⟨by simp, fun l hmem => by simpa using List.find?_eq_none.mp hbad l hmem⟩
          | tail _ hrest => exact ih h imp hrest

theorem checkAllImports_sound {allMods subset : List (String × Module)}
    (h : checkAllImports allMods subset = .ok ()) :
    ∀ fm ∈ subset, ∀ imp ∈ fm.2.imports, importLayers allMods imp.moduleName ≠ [] ∧
      ∀ l ∈ importLayers allMods imp.moduleName, Layer.canImport fm.2.layer l = true := by
  induction subset with
  | nil =>
    intro fm hmem; cases hmem
  | cons fm0 rest ih =>
    rcases fm0 with ⟨file, m⟩
    simp only [checkAllImports, bind, Except.bind] at h
    cases h0 : checkModuleImports allMods file m [] m.imports with
    | error e => simp [h0] at h
    | ok u =>
      simp [h0] at h
      intro fm hmem
      cases hmem with
      | head => exact checkModuleImports_sound h0
      | tail _ hrest => exact ih h fm hrest

/-- `TopoOrdered` relative to the names `all` of a whole program, of which `xs` may be a prefix. -/
def TopoOrderedIn (all : List String) (xs : List (String × Module)) : Prop :=
  ∀ (i : Nat) (hi : i < xs.length) (imp : ImportDecl),
    imp ∈ (xs[i]).2.imports →
    ((findBuiltinModule? imp.moduleName).isSome = true ∧
      (imp.moduleName = (xs[i]).2.name ∨ imp.moduleName ∉ all)) ∨
    ∃ (j : Nat) (_ : j < i), (xs[j]).2.name = imp.moduleName

/-- Strict topological dependency order: every imported module appears at a strictly smaller index.
    The exceptions are compiler-implemented modules with no library file in the program, and a
    library file using the compiler's half of its own module. -/
def TopoOrdered (xs : List (String × Module)) : Prop :=
  TopoOrderedIn (xs.map (fun fm => fm.2.name)) xs

private theorem list_partition_perm {α : Type} (p : α -> Bool) (xs : List α) :
    ((xs.partition p).1 ++ (xs.partition p).2).Perm xs := by
  induction xs with
  | nil => simp [List.partition_eq_filter_filter]
  | cons x rest ih =>
    simp only [List.partition_eq_filter_filter] at ih ⊢
    cases hpx : p x with
    | true =>
      simp [hpx]
      exact ih
    | false =>
      simp [hpx]
      have h1 : (List.filter p rest ++ x :: List.filter (fun a => !p a) rest).Perm
                (x :: (List.filter p rest ++ List.filter (fun a => !p a) rest)) :=
        List.perm_middle
      exact h1.trans (List.Perm.cons x ih)

private theorem topoOrdered_append_ready {all : List String} {sorted ready : List (String × Module)}
    (hSorted : TopoOrderedIn all sorted)
    (hReady : ∀ fm ∈ ready, ∀ imp ∈ fm.2.imports,
      ((findBuiltinModule? imp.moduleName).isSome = true ∧
        (imp.moduleName = fm.2.name ∨ imp.moduleName ∉ all)) ∨
      imp.moduleName ∈ sorted.map (fun x => x.2.name)) :
    TopoOrderedIn all (sorted ++ ready) := by
  intro i hi imp himp
  by_cases hlt : i < sorted.length
  · have hget : (sorted ++ ready)[i] = sorted[i] := List.getElem_append_left hlt
    rw [hget] at himp
    rcases hSorted i hlt imp himp with hb | ⟨j, hj, hname⟩
    · exact .inl (hget ▸ hb)
    have hjLen : j < sorted.length := Nat.lt_trans hj hlt
    refine .inr ⟨j, hj, ?_⟩
    rw [List.getElem_append_left hjLen]
    exact hname
  · have hge : sorted.length ≤ i := Nat.le_of_not_lt hlt
    have hget : (sorted ++ ready)[i] = ready[i - sorted.length]'(by
        have := List.length_append (as := sorted) (bs := ready)
        omega) := List.getElem_append_right hge
    rw [hget] at himp
    have hmemReady : ready[i - sorted.length]'(by
        have := List.length_append (as := sorted) (bs := ready)
        omega) ∈ ready := List.getElem_mem _
    rcases hReady _ hmemReady imp himp with hb | hinMap
    · exact .inl (hget ▸ hb)
    rcases List.mem_map.mp hinMap with ⟨target, hmemSorted, htargetName⟩
    rcases List.getElem_of_mem hmemSorted with ⟨j, hjLen, hjEq⟩
    refine .inr ⟨j, Nat.lt_of_lt_of_le hjLen hge, ?_⟩
    rw [List.getElem_append_left hjLen, hjEq]
    exact htargetName

theorem kahnSortLoop_perm {all : List String} {fuel : Nat} {rem sorted out : List (String × Module)}
    {done : List String} (h : kahnSortLoop all fuel rem sorted done = .ok out) :
    out.Perm (sorted ++ rem) := by
  induction fuel generalizing rem sorted done with
  | zero =>
    unfold kahnSortLoop at h
    cases rem with
    | nil =>
      simp at h
      subst h
      simp
    | cons _ _ => simp at h
  | succ fuel' ih =>
    unfold kahnSortLoop at h
    cases rem with
    | nil =>
      simp at h
      subst h
      simp
    | cons r0 rrest =>
      dsimp only at h
      generalize hpart :
        (r0 :: rrest).partition (fun fm => fm.2.imports.all (importReady all done fm.2)) = pair at h
      rcases pair with ⟨ready, waiting⟩
      cases ready with
      | nil =>
        cases waiting with
        | nil =>
          simp at h
          subst h
          have hp := list_partition_perm
            (fun fm : String × Module => fm.2.imports.all (importReady all done fm.2))
            (r0 :: rrest)
          rw [hpart] at hp
          simp at hp
        | cons _ _ => simp at h
      | cons rd0 rdrest =>
        have hih := ih h
        have hp := list_partition_perm
          (fun fm : String × Module => fm.2.imports.all (importReady all done fm.2))
          (r0 :: rrest)
        rw [hpart] at hp
        dsimp only at hp
        have hperm2 : ((sorted ++ (rd0 :: rdrest)) ++ waiting).Perm (sorted ++ (r0 :: rrest)) := by
          rw [List.append_assoc]
          exact List.Perm.append_left sorted hp
        exact hih.trans hperm2

theorem kahnSortLoop_topo {all : List String} {fuel : Nat} {rem sorted out : List (String × Module)}
    {done : List String}
    (hDone : done = sorted.map (fun fm => fm.2.name))
    (hTopo : TopoOrderedIn all sorted)
    (h : kahnSortLoop all fuel rem sorted done = .ok out) :
    TopoOrderedIn all out := by
  induction fuel generalizing rem sorted done with
  | zero =>
    unfold kahnSortLoop at h
    cases rem with
    | nil => simp at h; subst h; exact hTopo
    | cons _ _ => simp at h
  | succ fuel' ih =>
    unfold kahnSortLoop at h
    cases rem with
    | nil => simp at h; subst h; exact hTopo
    | cons r0 rrest =>
      dsimp only at h
      generalize hpart :
        (r0 :: rrest).partition (fun fm => fm.2.imports.all (importReady all done fm.2)) = pair at h
      rcases pair with ⟨ready, waiting⟩
      cases ready with
      | nil =>
        cases waiting with
        | nil => simp at h; subst h; exact hTopo
        | cons _ _ => simp at h
      | cons rd0 rdrest =>
        have hReadyAll : ∀ fm ∈ (rd0 :: rdrest),
            ∀ imp ∈ fm.2.imports, ((findBuiltinModule? imp.moduleName).isSome = true ∧
                (imp.moduleName = fm.2.name ∨ imp.moduleName ∉ all)) ∨
              imp.moduleName ∈ sorted.map (fun x => x.2.name) := by
          intro fm hmem imp himp
          have hfilt : (rd0 :: rdrest) =
              (r0 :: rrest).filter (fun fm => fm.2.imports.all (importReady all done fm.2)) := by
            have := congrArg Prod.fst hpart
            rw [List.partition_eq_filter_filter] at this
            exact this.symm
          rw [hfilt, List.mem_filter] at hmem
          have hall := List.all_eq_true.mp hmem.2 imp himp
          rcases Bool.or_eq_true _ _ ▸ hall with hdone | hb
          · have hmemDone := List.contains_iff_mem.mp hdone
            rw [hDone] at hmemDone
            exact .inr hmemDone
          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
              List.contains_eq_mem, decide_eq_false_iff_not] at hb
            exact .inl hb
        have hTopoNext := topoOrdered_append_ready hTopo hReadyAll
        have hDoneNext : done ++ (rd0 :: rdrest).map (fun fm => fm.2.name) =
            (sorted ++ (rd0 :: rdrest)).map (fun fm => fm.2.name) := by
          rw [hDone, List.map_append]
        exact ih hDoneNext hTopoNext h

/-! ### Top-Level Soundness Theorems for `validateAndSortModules` -/

private theorem validateAndSortModules_decompose {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    checkNoDupAndConstructs [] modules = .ok () ∧
    checkAllImports modules modules = .ok () ∧
    kahnSortLoop (modules.map (fun fm => fm.2.name)) (modules.length + 1) modules [] [] = .ok out := by
  unfold validateAndSortModules at h
  simp only [bind, Except.bind] at h
  cases h0 : checkReservedNames modules with
  | error e => simp [h0] at h
  | ok u0 =>
  simp only [h0] at h
  cases h1 : checkNoDupAndConstructs [] modules with
  | error e => simp [h1] at h
  | ok u1 =>
    simp [h1] at h
    cases h2 : checkAllImports modules modules with
    | error e => simp [h2] at h
    | ok u2 =>
      simp [h2] at h
      exact ⟨rfl, rfl, h⟩

/-- Validated output is an exact permutation of the input modules (no dropped or duplicated files). -/
theorem validateAndSortModules_perm {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    out.Perm modules := by
  have ⟨_, _, hkahn⟩ := validateAndSortModules_decompose h
  have hp := kahnSortLoop_perm hkahn
  simpa using hp

/-- All module names in a validated compilation unit are pairwise distinct. -/
theorem validateAndSortModules_nodup_names {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    (out.map (fun fm => fm.2.name)).Nodup := by
  have ⟨hnd, _, hkahn⟩ := validateAndSortModules_decompose h
  have hp : out.Perm modules := by simpa using kahnSortLoop_perm hkahn
  have ⟨hModNd, _⟩ := checkNoDupAndConstructs_nodup hnd
  exact (hp.map (fun fm => fm.2.name)).nodup_iff.mpr hModNd

/-- Every import in every validated module resolves to a compiler-implemented module, a module in `out`,
    or both, and `Layer.canImport` permits everything the name refers to. -/
theorem validateAndSortModules_layers_valid {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    ∀ fm ∈ out, ∀ imp ∈ fm.2.imports,
      ((∃ b, findBuiltinModule? imp.moduleName = some b) ∨ ∃ tf ∈ out, tf.2.name = imp.moduleName) ∧
      (∀ b, findBuiltinModule? imp.moduleName = some b → Layer.canImport fm.2.layer b.layer = true) ∧
      (∀ tf ∈ out, tf.2.name = imp.moduleName → Layer.canImport fm.2.layer tf.2.layer = true) := by
  have ⟨_, himps, hkahn⟩ := validateAndSortModules_decompose h
  have hp : out.Perm modules := by simpa using kahnSortLoop_perm hkahn
  intro fm hmem imp himp
  have ⟨hne, hall⟩ := checkAllImports_sound himps fm (hp.mem_iff.mp hmem) imp himp
  refine ⟨?_, fun b hb => hall _ (by simp [importLayers, hb]), fun tf htf hname => hall _ ?_⟩
  · cases hb : findBuiltinModule? imp.moduleName with
    | some b => exact .inl ⟨b, rfl⟩
    | none =>
      rcases List.exists_mem_of_ne_nil _ hne with ⟨l, hl⟩
      simp only [importLayers, hb, Option.map_none, Option.toList_none, List.nil_append, List.mem_map,
        List.mem_filter, beq_iff_eq] at hl
      rcases hl with ⟨tf, ⟨htf, hname⟩, _⟩
      exact .inr ⟨tf, hp.mem_iff.mpr htf, hname⟩
  · simp only [importLayers, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
    exact .inr ⟨tf, ⟨hp.mem_iff.mp htf, hname⟩, rfl⟩

/-- Every `ffi` module in a validated unit is a strict leaf (zero imports, `foreign` declarations
    or flat C-layout `record` declarations only, each passing `checkFfiSignature` / `checkFfiFlatRecord`). -/
theorem validateAndSortModules_ffi_strict_leaf {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    ∀ fm ∈ out, fm.2.layer = .ffi →
      fm.2.imports = [] ∧ ∀ d ∈ fm.2.decls,
        (∃ fd, d = .foreignDecl fd ∧ checkFfiSignature fm.1 (collectFfiFlatRecordNames fm.2) fd = .ok ()) ∨
        (∃ rd, d = .recordDecl rd ∧ checkFfiFlatRecord fm.1 fm.2 (collectFfiFlatRecordNames fm.2) rd = .ok ()) := by
  have ⟨hnd, _, hkahn⟩ := validateAndSortModules_decompose h
  have hp : out.Perm modules := by simpa using kahnSortLoop_perm hkahn
  intro fm hmem hffi
  have hchk := checkNoDupAndConstructs_constructs hnd fm (hp.mem_iff.mp hmem)
  exact ⟨checkLayerConstructs_ffi_no_imports hchk hffi,
         checkLayerConstructs_ffi_only_foreign_or_flat_record hchk hffi⟩

/-- Every `partial` function in a validated unit lives strictly in a `shell` module with no `decreases`. -/
theorem validateAndSortModules_partial_only_shell {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    ∀ fm ∈ out, ∀ f, .fn f ∈ fm.2.decls → f.isPartial = true →
      fm.2.layer = .shell ∧ f.decreases = none := by
  have ⟨hnd, _, hkahn⟩ := validateAndSortModules_decompose h
  have hp : out.Perm modules := by simpa using kahnSortLoop_perm hkahn
  intro fm hmem f hf hpart
  have hchk := checkNoDupAndConstructs_constructs hnd fm (hp.mem_iff.mp hmem)
  exact checkLayerConstructs_partial_only_shell hchk hf hpart

/-- Every `foreign` declaration in a validated unit lives strictly in an `ffi` module. -/
theorem validateAndSortModules_foreign_only_ffi {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    ∀ fm ∈ out, ∀ fd, .foreignDecl fd ∈ fm.2.decls → fm.2.layer = .ffi := by
  have ⟨hnd, _, hkahn⟩ := validateAndSortModules_decompose h
  have hp : out.Perm modules := by simpa using kahnSortLoop_perm hkahn
  intro fm hmem fd hfd
  have hchk := checkNoDupAndConstructs_constructs hnd fm (hp.mem_iff.mp hmem)
  exact checkLayerConstructs_foreign_only_ffi hchk hfd

/-- Validated modules are strictly topologically ordered (dependencies strictly precede dependents,
    establishing acyclicity of the import graph). -/
theorem validateAndSortModules_topological_order {modules out : List (String × Module)}
    (h : validateAndSortModules modules = .ok out) :
    TopoOrdered out := by
  have ⟨_, _, hkahn⟩ := validateAndSortModules_decompose h
  have hEmptyTopo : TopoOrderedIn (modules.map (fun fm => fm.2.name)) [] := by
    intro i hi; simp at hi
  have hp : out.Perm modules := by simpa using kahnSortLoop_perm hkahn
  intro i hi imp himp
  rcases kahnSortLoop_topo rfl hEmptyTopo hkahn i hi imp himp with ⟨hb, hself | hnone⟩ | hearlier
  · exact .inl ⟨hb, .inl hself⟩
  · exact .inl ⟨hb, .inr fun hin => hnone ((hp.map (fun fm => fm.2.name)).mem_iff.mp hin)⟩
  · exact .inr hearlier

/-- Discriminating proof (`C1-S1-2`): for ANY `file`, `flatRecs`, `name`, `cSymbol`, and types `a`, `b`, `c`,
    `checkFfiSignature` rejects parenthesized function-type returns `a -> (b -> c)` so FFI ABI
    checks match `TypeCheck.lean` (no closure across C ABI). -/
theorem checkFfiSignature_rejects_paren_arrow_return
    (file : String) (flatRecs : List String) (name cSymbol : String) (a b c : TyExpr) (sp1 sp2 sp3 : Span) :
    ∃ e, checkFfiSignature file flatRecs {
      name := name, cSymbol := cSymbol
      ty := .arrow a (.paren (.arrow b c sp1) sp2) sp3
      span := sp3
    } = .error e := by
  unfold checkFfiSignature
  cases hv : isValidCSymbol cSymbol
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [unwrapTyParens]
    have hChain :
        checkFfiSignature.collectChain 64 (TyExpr.arrow a (.paren (.arrow b c sp1) sp2) sp3) [] =
        ([a], .paren (.arrow b c sp1) sp2) := rfl
    simp only [hChain]
    cases ho : ownedFfiArrayElem? flatRecs a with
    | some elem =>
      simp [ho, unwrapTyParens, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw, forIn, List.forIn'_cons, List.forIn'_nil]
    | none =>
      cases hs : isFfiScalarRetTy a <;> cases hv2 : isFfiViewParamTy flatRecs a <;>
        simp [ho, hs, hv2, isFfiScalarRetTy, unwrapTyParens, bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw, forIn, List.forIn'_cons, List.forIn'_nil]

/-- Discriminating proof (`C1-S1-5`): for ANY `file`, `flatRecs`, `name`, `cSymbol`, `p1`, `sp`,
    `checkFfiSignature` accepts `Unit -> Int` (when `isValidCSymbol cSymbol = true`) while
    rejecting `p1 -> Unit -> Int` (non-sole `Unit` parameter). -/
theorem checkFfiSignature_unit_sole_param_only
    (file : String) (flatRecs : List String) (name cSymbol : String) (p1 : TyExpr) (sp : Span)
    (hValid : isValidCSymbol cSymbol = true) :
    (checkFfiSignature file flatRecs {
      name := name, cSymbol := cSymbol
      ty := .arrow (.unit sp) (.con "Int" [] [] sp) sp
      span := sp
    } = .ok ()) ∧
    (∃ e, checkFfiSignature file flatRecs {
      name := name, cSymbol := cSymbol
      ty := .arrow p1 (.arrow (.unit sp) (.con "Int" [] [] sp) sp) sp
      span := sp
    } = .error e) := by
  constructor
  · unfold checkFfiSignature
    simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [unwrapTyParens]
    have hChain :
        checkFfiSignature.collectChain 64 (TyExpr.arrow (.unit sp) (.con "Int" [] [] sp) sp) [] =
        ([.unit sp], .con "Int" [] [] sp) := rfl
    simp only [hChain]
    simp [ownedFfiArrayElem?, isFfiScalarRetTy, isFfiViewParamTy, isUnitTyExpr, unwrapTyParens,
      bind, Except.bind, pure, Except.pure, forIn, List.forIn'_cons, List.forIn'_nil]
  · unfold checkFfiSignature
    simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [unwrapTyParens]
    have hChain :
        checkFfiSignature.collectChain 64 (TyExpr.arrow p1 (.arrow (.unit sp) (.con "Int" [] [] sp) sp) sp) [] =
        ([p1, .unit sp], .con "Int" [] [] sp) := rfl
    simp only [hChain]
    have hu2 : isUnitTyExpr (.unit sp) = true := rfl
    have ho2 : ownedFfiArrayElem? flatRecs (.unit sp) = none := rfl
    have hs2 : isFfiScalarRetTy (.unit sp) = true := rfl
    cases ho1 : ownedFfiArrayElem? flatRecs p1 with
    | some elem =>
      simp [ho1, ho2, hs2, hu2, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw, forIn, List.forIn'_cons]
    | none =>
      cases hs1 : isFfiScalarRetTy p1 <;> cases hv1 : isFfiViewParamTy flatRecs p1 <;> cases hu1 : isUnitTyExpr p1 <;>
        simp [ho1, ho2, hs1, hv1, hs2, hu1, hu2, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw, forIn, List.forIn'_cons]

/-- Discriminating proof (`C1-S1-9`): parenthesized borrows `&((String))` are accepted by
    `isFfiSafeTy` (for any lifetime and spans), while `&((Int))` is rejected. -/
theorem isFfiSafeTy_paren_borrow_string (lt? : Option String) (sp1 sp2 sp3 : Span) :
    isFfiSafeTy (.borrow lt? (.paren (.paren (.con "String" [] [] sp1) sp2) sp3) sp3) = true ∧
    isFfiSafeTy (.borrow lt? (.paren (.con "Int" [] [] sp1) sp2) sp3) = false := by
  exact ⟨rfl, rfl⟩

/-! ### Stage 5–7 C Symbol Hygiene, Flat FFI Records & Decoupled FFI View/Buffer Safety -/

theorem isValidCSymbol_rejects_empty : isValidCSymbol "" = false := rfl

theorem isReservedCSymbol_rejects_libc_symbols :
    isReservedCSymbol "main" = true ∧
    isReservedCSymbol "exit" = true ∧
    isReservedCSymbol "abort" = true ∧
    isReservedCSymbol "system" = true ∧
    isReservedCSymbol "malloc" = true ∧
    isReservedCSymbol "free" = true ∧
    isReservedCSymbol "printf" = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Any symbol starting with `"__"` or `"_<UPPER>"` (C11 reserved identifier namespace) is rejected. -/
theorem isValidCSymbol_rejects_c11_double_underscore (tail : String) :
    isValidCSymbol ("__" ++ tail) = false := by
  unfold isValidCSymbol isReservedCSymbol
  have hStart : ("__" ++ tail).startsWith "__" = true := by
    simp [String.toList_append]
  have hCs : ("__" ++ tail).toList = '_' :: '_' :: tail.toList := by
    simp [String.toList_append]
  rw [hCs, hStart]
  simp

/-- Any symbol starting with `"xylem_"` or `"xy_fn_"` / `"xy_drop_"` / `"xy_clone_"` is rejected. -/
theorem isValidCSymbol_rejects_xylem_prefix (tail : String) :
    isValidCSymbol ("xylem_" ++ tail) = false ∧
    isValidCSymbol ("xy_fn_" ++ tail) = false ∧
    isValidCSymbol ("xy_drop_" ++ tail) = false ∧
    isValidCSymbol ("xy_clone_" ++ tail) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isValidCSymbol isReservedCSymbol
    have hStart : ("xylem_" ++ tail).startsWith "xylem_" = true := by
      simp [String.toList_append]
    have hCs : ("xylem_" ++ tail).toList = 'x' :: 'y' :: 'l' :: 'e' :: 'm' :: '_' :: tail.toList := by
      simp [String.toList_append]
    rw [hCs]; simp [hStart]
  · unfold isValidCSymbol isReservedCSymbol
    have hStart : ("xy_fn_" ++ tail).startsWith "xy_fn_" = true := by
      simp [String.toList_append]
    have hCs : ("xy_fn_" ++ tail).toList = 'x' :: 'y' :: '_' :: 'f' :: 'n' :: '_' :: tail.toList := by
      simp [String.toList_append]
    rw [hCs]; simp [hStart]
  · unfold isValidCSymbol isReservedCSymbol
    have hStart : ("xy_drop_" ++ tail).startsWith "xy_drop_" = true := by
      simp [String.toList_append]
    have hCs : ("xy_drop_" ++ tail).toList = 'x' :: 'y' :: '_' :: 'd' :: 'r' :: 'o' :: 'p' :: '_' :: tail.toList := by
      simp [String.toList_append]
    rw [hCs]; simp [hStart]
  · unfold isValidCSymbol isReservedCSymbol
    have hStart : ("xy_clone_" ++ tail).startsWith "xy_clone_" = true := by
      simp [String.toList_append]
    have hCs : ("xy_clone_" ++ tail).toList = 'x' :: 'y' :: '_' :: 'c' :: 'l' :: 'o' :: 'n' :: 'e' :: '_' :: tail.toList := by
      simp [String.toList_append]
    rw [hCs]; simp [hStart]

theorem checkFfiFlatRecord_rejects_linear (file : String) (m : Module) (flatRecs : List String)
    (rd : RecordDecl) (hLin : rd.isLinear = true) :
    ∃ err, checkFfiFlatRecord file m flatRecs rd = .error err := by
  unfold checkFfiFlatRecord
  simp [hLin, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem checkFfiFlatRecord_rejects_polymorphic (file : String) (m : Module) (flatRecs : List String)
    (rd : RecordDecl) (hPoly : rd.lifetimeParams ≠ [] ∨ rd.typeParams ≠ []) :
    ∃ err, checkFfiFlatRecord file m flatRecs rd = .error err := by
  unfold checkFfiFlatRecord
  cases hLin : rd.isLinear
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hCond : (!rd.lifetimeParams.isEmpty || !rd.typeParams.isEmpty) = true := by
      rcases hPoly with h | h
      · cases hL : rd.lifetimeParams with
        | nil => exact absurd hL h
        | cons _ _ => rfl
      · cases hT : rd.typeParams with
        | nil => exact absurd hT h
        | cons _ _ => simp
    simp [hCond, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem checkFfiFlatRecord_rejects_empty (file : String) (m : Module) (flatRecs : List String)
    (rd : RecordDecl) (hEmpty : rd.fields = []) :
    ∃ err, checkFfiFlatRecord file m flatRecs rd = .error err := by
  unfold checkFfiFlatRecord
  cases hLin : rd.isLinear
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hPoly : (!rd.lifetimeParams.isEmpty || !rd.typeParams.isEmpty)
    · simp [hEmpty, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem checkFfiSignature_rejects_invalid_symbol (file : String) (flatRecs : List String)
    (fd : ForeignDecl) (hBad : isValidCSymbol fd.cSymbol = false) :
    ∃ err, checkFfiSignature file flatRecs fd = .error err := by
  unfold checkFfiSignature
  simp [hBad]

/-- Foreign functions cannot return a borrowed `&String` (even parenthesized). -/
theorem checkFfiSignature_rejects_borrow_return (file : String) (flatRecs : List String)
    (name cSymbol : String) (lt? : Option String) (sp : Span) :
    ∃ err, checkFfiSignature file flatRecs {
      name := name, cSymbol := cSymbol
      ty := .arrow (.con "Int" [] [] sp) (.paren (.borrow lt? (.con "String" [] [] sp) sp) sp) sp
      span := sp
    } = .error err := by
  unfold checkFfiSignature
  cases hv : isValidCSymbol cSymbol
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [unwrapTyParens]
    have hChain :
        checkFfiSignature.collectChain 64
          (TyExpr.arrow (.con "Int" [] [] sp) (.paren (.borrow lt? (.con "String" [] [] sp) sp) sp) sp) [] =
        ([.con "Int" [] [] sp], .paren (.borrow lt? (.con "String" [] [] sp) sp) sp) := rfl
    simp only [hChain]
    simp [ownedFfiArrayElem?, isFfiScalarRetTy, isFfiViewParamTy, isUnitTyExpr, unwrapTyParens,
      bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      forIn, List.forIn'_cons, List.forIn'_nil]

/-- Foreign functions accept at most ONE uniquely owned `Array T` fill-buffer parameter. -/
theorem checkFfiSignature_rejects_two_owned_arrays (file : String) (flatRecs : List String)
    (name cSymbol : String) (sp : Span) :
    ∃ err, checkFfiSignature file flatRecs {
      name := name, cSymbol := cSymbol
      ty := .arrow (.con "Array" [] [.con "Byte" [] [] sp] sp)
              (.arrow (.con "Array" [] [.con "Byte" [] [] sp] sp)
                (.con "Array" [] [.con "Byte" [] [] sp] sp) sp) sp
      span := sp
    } = .error err := by
  unfold checkFfiSignature
  cases hv : isValidCSymbol cSymbol
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [unwrapTyParens]
    have hChain :
        checkFfiSignature.collectChain 64
          (TyExpr.arrow (.con "Array" [] [.con "Byte" [] [] sp] sp)
            (.arrow (.con "Array" [] [.con "Byte" [] [] sp] sp)
              (.con "Array" [] [.con "Byte" [] [] sp] sp) sp) sp) [] =
        ([.con "Array" [] [.con "Byte" [] [] sp] sp, .con "Array" [] [.con "Byte" [] [] sp] sp],
         .con "Array" [] [.con "Byte" [] [] sp] sp) := rfl
    simp only [hChain]
    simp [ownedFfiArrayElem?, isFfiElemTy, unwrapTyParens, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw, forIn, List.forIn'_cons, List.forIn'_nil]

/-- Stage 6 decoupled zero-copy FFI views (`&Array Float32`, `Slice 'a Float32`, `StrSlice 'a`)
    are all accepted as FFI parameters. -/
theorem isFfiViewParamTy_stage6_views_accepted (flatRecs : List String) (sp : Span) :
    isFfiViewParamTy flatRecs (.borrow (some "a") (.con "Array" [] [.con "Float32" [] [] sp] sp) sp) = true ∧
    isFfiViewParamTy flatRecs (.con "Slice" ["a"] [.con "Float32" [] [] sp] sp) = true ∧
    isFfiViewParamTy flatRecs (.con "StrSlice" ["a"] [] sp) = true :=
  ⟨rfl, rfl, rfl⟩

/-- `partial` functions cannot also carry a `decreases` termination measure. -/
theorem checkDeclForLayer_rejects_partial_with_decreases (file : String) (m : Module)
    (f : FnDecl) (dec : Expr)
    (hPartial : f.isPartial = true) (hDec : f.decreases = some dec) :
    ∃ err, checkDeclForLayer file m (.fn f) = .error err := by
  unfold checkDeclForLayer
  cases hL : m.layer <;> simp [hPartial, hDec, Layer.allowsLinearIoAndPartial]

/-- `ffi` modules strictly reject function definitions, standalone signatures, and `data` ADTs. -/
theorem checkDeclForLayer_ffi_rejects_fn_sig_data (file : String) (m : Module)
    (hFfi : m.layer = .ffi) :
    (∀ f, ∃ err, checkDeclForLayer file m (.fn f) = .error err) ∧
    (∀ s, ∃ err, checkDeclForLayer file m (.sig s) = .error err) ∧
    (∀ d, ∃ err, checkDeclForLayer file m (.dataDecl d) = .error err) := by
  refine ⟨fun f => ?_, fun s => ?_, fun d => ?_⟩ <;>
    simp [checkDeclForLayer, hFfi]

end Xylem.Core
