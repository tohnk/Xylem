import Xylem.Proofs.Core.Isar

namespace Xylem.Proofs.Core.HolInterface
open Xylem.Core

/-!
Changing signature between a module and a proof client. We prove the
transport law for **any** compositional interpretation, rather than relying
on printed names, sampled substitutions or a list of supported tactics.
This is a change-of-signature theorem, not a proof that every primitive
inference rule has a model or that every definition is admissible.
-/

private theorem mapM_transport {X Y V : Type} {f : X → Except String Y} {p : X → V} {q : Y → V}
    (leaf : ∀ x y, f x = .ok y → q y = p x)
    {xs : List X} {ys : List Y} (ok : xs.mapM f = .ok ys) : ys.map q = xs.map p := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · contradiction
    next y fy =>
      split at ok
      · contradiction
      next zs fzs =>
        cases ok
        simp only [List.map_cons, leaf x y fy, ih fzs]

/-- Simultaneous specialization: a replacement is *not* itself substituted.
    This matters e.g. when swapping two type variables. -/
def specialize (σ : List (String × HolTy)) : HolTy → HolTy
  | .tvar n => match σ.find? (fun (k, _) => k == n) with | some (_, t) => t | none => .tvar n
  | .array a => .array (specialize σ a)
  | .arena a => .arena (specialize σ a)
  | .arrow a b => .arrow (specialize σ a) (specialize σ b)
  | .tuple ts => .tuple (ts.map (specialize σ))
  | .adt n ts => .adt n (ts.map (specialize σ))
  | t => t

theorem substHolTyChecked_exact {σ : List (String × HolTy)} {fuel : Nat} {t u : HolTy}
    (ok : substHolTyChecked fuel σ t = .ok u) : u = specialize σ t := by
  induction fuel generalizing t u with
  | zero => contradiction
  | succ fuel ih =>
    have lst {ts us : List HolTy} (h : ts.mapM (substHolTyChecked fuel σ) = .ok us) :
        us = ts.map (specialize σ) := by
      simpa using mapM_transport (q := id) (p := specialize σ) (fun _ _ => ih) h
    cases t <;> simp only [substHolTyChecked, specialize, bind, Except.bind] at ok ⊢
    all_goals repeat' first | split at ok | contradiction
    all_goals cases ok <;> first | rfl | (congr 1 <;> first | apply ih; assumption | apply lst; assumption) | simp_all only

/-- No two successful leaves, including a local name and an already
    qualified name, can be identified by the production renamer. -/
theorem qualifyConst_injective {m x y z : String} {ns : List String}
    (hx : qualifyConst m ns x = .ok z) (hy : qualifyConst m ns y = .ok z) : x = y := by
  have capture (n : String) (hn : n ∈ ns) (h : (m ++ "." ++ n) ∉ ns) :
      qualifyConst m ns (m ++ "." ++ n) ≠ .ok (m ++ "." ++ n) := by
    have starts : (m ++ "." ++ n).startsWith (m ++ ".") := by
      rw [String.startsWith_string_iff]; exact ⟨n.toList, (String.toList_append ..).symm⟩
    have found : ns.any (fun c => m ++ "." ++ c == m ++ "." ++ n) :=
      List.any_eq_true.mpr ⟨n, hn, by simp⟩
    simp only [qualifyConst, starts, found, List.contains_iff_mem, h, Bool.true_and,
      ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  by_cases a : x ∈ ns <;> by_cases b : y ∈ ns
  · simp [qualifyConst, a, b] at hx hy
    apply String.toList_injective
    simpa using congrArg String.toList (hx.trans hy.symm)
  · simp [qualifyConst, a] at hx
    have eq : y = z := by unfold qualifyConst at hy; simp [b] at hy; split at hy <;> simp_all
    rw [← eq] at hx; subst y; subst z; exact absurd hy (capture _ a b)
  · simp [qualifyConst, b] at hy
    have eq : x = z := by unfold qualifyConst at hx; simp [a] at hx; split at hx <;> simp_all
    rw [← eq] at hy; subst x; subst z; exact absurd hx (capture _ b a)
  · simp [qualifyConst, a, b] at hx hy
    split at hx <;> split at hy <;> simp_all

/-- The carrier may itself be a function from variable environments to
    values. The binder operation receives the unchanged name, its interpreted
    type, and the body (so it can supply a shadowing environment). The
    operator constructors distinguish e.g. implication from conjunction. -/
structure Algebra (V : Type) where
  atom : String → HolTy → V
  symbol : String → HolTy → V
  literal : HolTerm → V
  unary : (HolTerm → HolTerm) → V → V
  binary : (HolTerm → HolTerm → HolTerm) → V → V → V
  branch : V → V → V → V
  scope : (String → HolTy → HolTerm → HolTerm) → String → HolTy → V → V
  ctor : String → String → List V → HolTy → V
  onMatch : V → String → List (String × List (String × HolTy) × V) → HolTy → V

def params (τ : HolTy → HolTy) (xs : List (String × HolTy)) :=
  xs.map fun (n, t) => (n, τ t)

def denote {V : Type} (a : Algebra V) (ρ : String → String) (τ : HolTy → HolTy) : HolTerm → V
  | .var n t => a.atom n (τ t)
  | .const n t => a.symbol (ρ n) (τ t)
  | .app l r => a.binary .app (denote a ρ τ l) (denote a ρ τ r)
  | .eq l r => a.binary .eq (denote a ρ τ l) (denote a ρ τ r)
  | .and l r => a.binary .and (denote a ρ τ l) (denote a ρ τ r)
  | .or l r => a.binary .or (denote a ρ τ l) (denote a ρ τ r)
  | .imp l r => a.binary .imp (denote a ρ τ l) (denote a ρ τ r)
  | .add l r => a.binary .add (denote a ρ τ l) (denote a ρ τ r)
  | .sub l r => a.binary .sub (denote a ρ τ l) (denote a ρ τ r)
  | .mul l r => a.binary .mul (denote a ρ τ l) (denote a ρ τ r)
  | .ediv l r => a.binary .ediv (denote a ρ τ l) (denote a ρ τ r)
  | .emod l r => a.binary .emod (denote a ρ τ l) (denote a ρ τ r)
  | .lt l r => a.binary .lt (denote a ρ τ l) (denote a ρ τ r)
  | .le l r => a.binary .le (denote a ρ τ l) (denote a ρ τ r)
  | .not p => a.unary .not (denote a ρ τ p)
  | .neg p => a.unary .neg (denote a ρ τ p)
  | .ite c l r => a.branch (denote a ρ τ c) (denote a ρ τ l) (denote a ρ τ r)
  | .lam n t p => a.scope .lam n (τ t) (denote a ρ τ p)
  | .forall n t p => a.scope .forall n (τ t) (denote a ρ τ p)
  | .exists n t p => a.scope .exists n (τ t) (denote a ρ τ p)
  | .ctorApp d c xs t => a.ctor d c (xs.map (denote a ρ τ)) (τ t)
  | .matchCtor s d arms t => a.onMatch (denote a ρ τ s) d
      (arms.map fun arm => (arm.1, params τ arm.2.1, denote a ρ τ arm.2.2)) (τ t)
  | l => a.literal l
termination_by term => sizeOf term
decreasing_by
  all_goals simp_wf <;> first | omega | skip
  all_goals
    rename_i h
    have lt := List.sizeOf_lt_of_mem h
    try rcases arm with ⟨_, _, _⟩; simp at lt ⊢
    omega

private theorem params_transport {f : HolTy → Except String HolTy} {τ : HolTy → HolTy}
    (ty : ∀ t u, f t = .ok u → u = τ t) (δ : HolTy → HolTy)
    {ps qs : List (String × HolTy)}
    (ok : ps.mapM (fun (n,t) => do .ok (n, ← f t) : _ → Except String _) = .ok qs) :
    params δ qs = params (δ ∘ τ) ps := by
  apply mapM_transport _ ok
  intro ⟨n,t⟩ y h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  next u hu => cases h; simp [ty t u hu]

set_option maxHeartbeats 800000 in
/-- Changing signature before interpreting a term is exactly interpreting
    the original in the pulled-back signature. This includes the ordered
    constructor operands, scrutinee, *each* set of pattern binders and body. -/
theorem mapSignature_transport {V : Type} (a : Algebra V)
    {f : String → Except String String} {g : HolTy → Except String HolTy}
    {ρ : String → String} {τ : HolTy → HolTy}
    (name : ∀ x y, f x = .ok y → y = ρ x) (ty : ∀ t u, g t = .ok u → u = τ t)
    (r : String → String) (δ : HolTy → HolTy) {fuel : Nat} {msg : String} {t u : HolTerm}
    (ok : mapSignatureChecked fuel msg f g t = .ok u) :
    denote a r δ u = denote a (r ∘ ρ) (δ ∘ τ) t := by
  induction fuel generalizing t u with
  | zero => contradiction
  | succ fuel ih =>
    have args {xs ys : List HolTerm} (h : xs.mapM (mapSignatureChecked fuel msg f g) = .ok ys) :
        ys.map (denote a r δ) = xs.map (denote a (r ∘ ρ) (δ ∘ τ)) :=
      mapM_transport (fun _ _ => ih) h
    have arms {xs ys : List (String × List (String × HolTy) × HolTerm)}
        (h : xs.mapM (fun (c,ps,b) => do
          let qs ← ps.mapM fun (n,t) => do .ok (n, ← g t)
          .ok (c, qs, ← mapSignatureChecked fuel msg f g b) : _ → Except String _) = .ok ys) :
        (ys.map fun e => (e.1, params δ e.2.1, denote a r δ e.2.2)) =
        (xs.map fun e => (e.1, params (δ ∘ τ) e.2.1, denote a (r ∘ ρ) (δ ∘ τ) e.2.2)) := by
      apply mapM_transport _ h
      intro ⟨c,ps,b⟩ y one
      simp only [bind, Except.bind] at one
      split at one
      · contradiction
      next qs hq =>
        split at one
        · contradiction
        next b' hb =>
          cases one
          dsimp only; rw [params_transport ty δ hq, ih hb]
    cases t <;> simp only [mapSignatureChecked, bind, Except.bind] at ok
    all_goals repeat' first | split at ok | contradiction
    all_goals
      cases ok
      simp only [denote, Function.comp_apply]
      try congr 1 <;> first | apply ih; assumption | apply args; assumption | apply arms; assumption |
        (congr 1 <;> first | apply name; assumption | apply ty; assumption)

/-- The source file resolves just its local value names under the namespace
    of the defining module. Imported names and lexical binders stay put. -/
def qualified (m : String) (ns : List String) (x : String) :=
  if x ∈ ns then m ++ "." ++ x else x

private theorem qualifyConst_exact (m : String) (ns : List String) (x y : String)
    (ok : qualifyConst m ns x = .ok y) : y = qualified m ns x := by
  unfold qualifyConst at ok
  split at ok
  · next h => cases ok; simp [qualified, List.contains_iff_mem.mp h]
  next h => split at ok <;> first | contradiction | cases ok; simp_all [qualified]

/-- The same law applies to every transparent body and contract, not
    just theorem conclusions. -/
theorem rename_transport {V : Type} (a : Algebra V) (r : String → String) (δ : HolTy → HolTy)
    {m : String} {ns : List String} {f : Nat} {t u : HolTerm}
    (ok : renameHolConstsChecked f m ns t = .ok u) :
    denote a r δ u = denote a (r ∘ qualified m ns) δ t :=
  mapSignature_transport a (qualifyConst_exact m ns) (τ := id)
    (fun _ _ h => (Except.ok.inj h).symm) r δ ok

theorem qualifyModuleConsts_transport {V : Type} (a : Algebra V)
    {m : String} {ns : List String} {th out : Thm}
    (ok : Thm.qualifyModuleConsts m ns th = .ok out) :
    th.hyps = [] ∧ out.hyps = [] ∧
    ∀ δ, denote a id δ out.concl = denote a (qualified m ns) δ th.concl := by
  unfold Thm.qualifyModuleConsts at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · contradiction
  next closed =>
    split at ok
    · contradiction
    split at ok
    · contradiction
    next body h =>
      cases ok
      exact ⟨by simpa using closed, rfl, fun δ => rename_transport a id δ h⟩

theorem typeInst_transport {V : Type} (a : Algebra V) (r : String → String) (δ : HolTy → HolTy)
    {σ : List (String × HolTy)} {th out : Thm} (ok : Thm.typeInst σ th = .ok out) :
    denote a r δ out.concl = denote a r (δ ∘ specialize σ) th.concl ∧
    out.hyps.map (denote a r δ) = th.hyps.map (denote a r (δ ∘ specialize σ)) := by
  have step (x y : HolTerm) (h : substTermTyChecked 1024 σ x = .ok y) :
      denote a r δ y = denote a r (δ ∘ specialize σ) x :=
    mapSignature_transport a (ρ := id) (fun _ _ h => (Except.ok.inj h).symm)
      (fun _ _ h => substHolTyChecked_exact h) r δ h
  unfold Thm.typeInst at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  next c hc =>
    split at ok
    · contradiction
    next hs hhs =>
      repeat' first | split at ok | contradiction
      cases ok
      exact ⟨step _ _ hc, mapM_transport step hhs⟩

/-- The composed client operation. The qualified, instantiated statement
    has the same denotation as the source with the client's interpretation
    of its constants and its simultaneous assignment of types. No assumption
    is introduced. This says nothing about correctness of the source proof. -/
theorem import_specialization {V : Type} (a : Algebra V) {m : String} {ns : List String}
    {σ : List (String × HolTy)} {th qualifiedThm out : Thm}
    (pub : Thm.qualifyModuleConsts m ns th = .ok qualifiedThm)
    (inst : Thm.typeInst σ qualifiedThm = .ok out) :
    th.hyps = [] ∧ out.hyps = [] ∧
    denote a id id out.concl = denote a (qualified m ns) (specialize σ) th.concl := by
  obtain ⟨initial, closed, same⟩ := qualifyModuleConsts_transport a pub
  obtain ⟨concl, hyps⟩ := typeInst_transport a id id inst
  exact ⟨initial, by simpa [closed] using hyps, concl.trans (same _)⟩

/-- Even a caller-supplied tactic can release an optional equation only by
    producing a closed kernel theorem of the exact descent obligation. -/
theorem certifiedDescent_closed {prove : HolTerm → Except String Thm}
    {ps : List (String × HolTy)} {vc : RawVC} (ok : certifiedDescent prove ps vc) :
    let goal := HolTerm.mkForalls (ps ++ vc.extraBinders) (HolTerm.mkImps vc.hyps vc.prop)
    freeVarNamesChecked 1024 goal = .ok [] ∧
    ∃ th, prove goal = .ok th ∧ th.hyps = [] ∧ alphaEq 1024 th.concl goal := by
  simp only [certifiedDescent] at ok
  split at ok
  · next th free found => exact ⟨free, th, found, by simpa using ok⟩
  · contradiction

/-- From the actual interface builder all the way to an instantiated client
    theorem. No requirement that a source name be unique in another module. -/
theorem published_specialization {V : Type} (a : Algebra V) {tm : TModule}
    {ex : HolModuleExport} {pcs : List FnPrecond} {facts : List (String × Thm)}
    {i : VerifiedInterface} {n : String} {th out : Thm} {σ : List (String × HolTy)}
    (built : buildVerifiedInterface tm ex.theory pcs facts = .ok i)
    (mem : (n, th) ∈ (ex.publish i).theorems) (inst : Thm.typeInst σ th = .ok out) :
    ∃ name original, (name, original) ∈ facts ∧ n = s!"{tm.name}.{name}" ∧
      original.hyps = [] ∧ out.hyps = [] ∧ tm.leaksPrivate original.concl = false ∧
      denote a id id out.concl = denote a (qualified tm.name tm.holPublicValues)
        (specialize σ) original.concl := by
  have h : (n, th) ∈ i.theorems := by unfold HolModuleExport.publish at mem; split at mem <;> exact mem
  obtain ⟨_, name, original, origin, rfl, closed, safe, pub⟩ :=
    (Isar.buildVerifiedInterface_respects_opaque_exports _ _ _ _ _ built).2.2 _ h
  obtain ⟨_, noHyps, same⟩ := import_specialization a pub inst
  exact ⟨_, _, origin, rfl, closed, noHyps, safe, same⟩

/-- Local definitions reachable by following references, including through
    intermediates and higher-order calls. -/
inductive Reaches (thy : HolTheory) : HolFnDef → HolFnDef → Prop where
  | refl (d) : Reaches thy d d
  | step {d e f} : e ∈ thy.defs → e.name ∈ termConstRefsChecked (thy.defs.map (·.name)) 1024 d.body →
      Reaches thy e f → Reaches thy d f

theorem proofTheory_closed {ex : HolModuleExport} {d f : HolFnDef}
    (hd : d ∈ ex.proofTheory.defs) (reach : Reaches ex.theory d f) : f.name ∉ ex.opaqueRecursion := by
  induction reach with
  | refl d =>
    intro blocked
    simp only [HolModuleExport.proofTheory, Isar.stripFromSeeds_eq] at hd
    have kept := (List.mem_filter.mp hd).2
    simp at kept
    exact kept (Isar.closeTaintLoop_mono _ _ _ _ blocked)
  | step mem edge _ ih => exact ih (Isar.stripFromSeeds_closed_under_calls _ _ _ _ hd mem edge)

/-- A published equation cannot be a back door to a blocked recursive
    group. Parsing the same signature, however, remains possible. -/
theorem publish_excludes_pending {ex : HolModuleExport} {i : VerifiedInterface} {d src f : HolFnDef}
    (hd : d ∈ (ex.publish i).exposedDefs) (hs : src ∈ ex.theory.defs)
    (name : s!"{i.moduleName}.{src.name}" = d.name) (reach : Reaches ex.theory src f) :
    f.name ∉ ex.opaqueRecursion := by
  unfold HolModuleExport.publish at hd
  split at hd
  next empty => simp [List.isEmpty_iff.mp empty]
  next =>
    rcases List.mem_map.mp (List.contains_iff_mem.mp (List.mem_filter.mp hd).2) with ⟨other, ho, eq⟩
    have same : src.name = other.name := by
      apply String.toList_injective
      have h : i.moduleName ++ "." ++ src.name = i.moduleName ++ "." ++ other.name := name.trans eq.symm
      simpa using congrArg String.toList h
    apply proofTheory_closed (d := src) _ reach
    simp only [HolModuleExport.proofTheory, Isar.stripFromSeeds_eq] at ho ⊢
    exact List.mem_filter.mpr ⟨hs, by rw [same]; exact (List.mem_filter.mp ho).2⟩

end Xylem.Proofs.Core.HolInterface
