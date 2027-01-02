import Xylem.Proofs.Core.HolConditions

namespace Xylem.Proofs.Core.HolGuards
open Xylem.Core Xylem.Proofs.Core.HolEntry Xylem.Proofs.Core.HolChecked Xylem.Proofs.Core.HolConditions

/-!
The production exporter works **backwards** from the final `otherwise` when
building terms and **forwards** when generating obligations. Relate both to
one decision tree. `no` continues the current guard list; `yes` may itself
contain a nested guard block. The number of siblings is not bounded by fuel.
-/

inductive Decision where
  | leaf (e : Calc)
  | arm (test : Test) (yes no : Decision) (sp : Span)

/-- Both forms are needed: a standalone expression and the remaining arms
    when this is the false continuation of a preceding guard. -/
def Decision.code : Decision → TExpr × List TGuardBranch
  | .leaf e => (e.source, [⟨none, e.source⟩])
  | .arm t y n sp =>
    let gs := ⟨some t.source, y.code.1⟩ :: n.code.2
    (.caseGuards gs .int sp, gs)

def Decision.source (d : Decision) := d.code.1
def Decision.arms (d : Decision) := d.code.2

def Decision.depth : Decision → Nat
  | .leaf e => e.depth
  | .arm t y n _ => max t.depth (max (y.depth + 1) n.depth)

def Decision.term (σ : Aliases) : Decision → HolTerm
  | .leaf e => e.term σ
  | .arm t y n _ => .ite (t.term σ) (y.term σ) (n.term σ)

def Decision.goals (σ : Aliases) (extra : List (String × HolTy)) (path : List HolTerm) : Decision → List RawVC
  | .leaf e => e.goals σ extra path
  | .arm t y n _ => t.goals σ extra path ++ y.goals σ extra (path ++ [t.term σ]) ++
      n.goals σ extra (path ++ [.not (t.term σ)])

def Decision.Bound (adts : List HolAdtDef) (roots : List (String × HolTy)) (env locals : ValEnv)
    (σ : Aliases) : Decision → Prop
  | .leaf e => e.Bound adts roots env locals σ
  | .arm t y n _ => t.Bound adts roots env locals σ ∧ y.Bound adts roots env locals σ ∧ n.Bound adts roots env locals σ

def Decision.run (locals : ValEnv) : Decision → EvalResult
  | .leaf e => e.run locals
  | .arm t y n _ =>
    match t.run locals with
    | .ok (.bool true) => y.run locals
    | .ok (.bool false) => n.run locals
    | .ok _ => .internalError "non-Bool condition"
    | err => err

variable {σ : Aliases} {tm : TModule} {fuel : Nat} {d : Decision}

private theorem complete (d : Decision) : checkGuardsExhaustive d.arms = .ok () := by
  induction d with
  | leaf => rfl
  | arm t y n sp _ ih =>
    change checkGuardsExhaustive (⟨some t.source, y.source⟩ :: n.arms) = _
    unfold checkGuardsExhaustive at *
    rw [List.reverse_cons]
    cases h : n.arms.reverse with
    | nil => rw [h] at ih; contradiction
    | cons last earlier =>
      rw [h] at ih
      simp [List.any_append] at ih ⊢
      exact ih

private theorem prepend_term {term : TExpr → Except String HolTerm} {c b : TExpr} {gs : List TGuardBranch}
    {p x y : HolTerm} (ok : checkGuardsExhaustive (⟨some c, b⟩ :: gs) = .ok ())
    (hc : term c = .ok p) (hb : term b = .ok x) (rest : translateGuardBlock term gs = .ok y) :
    translateGuardBlock term (⟨some c, b⟩ :: gs) = .ok (.ite p x y) := by
  unfold translateGuardBlock at *
  rw [ok, List.reverse_cons]
  cases hv : checkGuardsExhaustive gs <;> rw [hv] at rest
  · contradiction
  cases hr : gs.reverse with
  | nil => rw [hr] at rest; contradiction
  | cons last earlier =>
    rw [hr] at rest
    simp only [List.cons_append] at rest ⊢
    cases hl : term last.body <;> rw [hl] at rest
    · contradiction
    simp only [List.foldlM_append, bind, Except.bind] at rest ⊢
    rw [rest]
    simp [List.foldlM, hb, hc]; rfl

private theorem term_step (used : List String) (gs : List TGuardBranch) (sp : Span) :
    texprToHol (fuel+1) tm σ used (.caseGuards gs .int sp) =
    translateGuardBlock (texprToHol fuel tm σ used) gs := rfl

private theorem term_forms (used : List String) (h : d.depth ≤ fuel) :
    translateGuardBlock (texprToHol fuel tm σ used) d.arms = .ok (d.term σ) ∧
    texprToHol (fuel+1) tm σ used d.source = .ok (d.term σ) := by
  induction d generalizing fuel with
  | leaf e =>
    change e.depth ≤ fuel at h
    refine ⟨?_, HolChecked.term_generated (e := e) (by omega) used⟩
    change (do let x ← texprToHol fuel tm σ used e.source; Except.ok x) = Except.ok _
    rw [HolChecked.term_generated h]; rfl
  | arm t y n sp iy ino =>
    simp only [Decision.depth] at h
    have yes : texprToHol fuel tm σ used y.source = .ok (y.term σ) := by
      cases fuel
      · omega
      · exact (iy (by omega)).2
    have ht := prepend_term (complete (.arm t y n sp)) (Test.term_generated (t := t) (by omega) used)
      yes (ino (by omega)).1
    exact ⟨ht, (term_step used _ sp).trans ht⟩

/-- The reverse fold constructs exactly the ordered nest of HOL conditionals. -/
theorem Decision.term_generated (used : List String) (h : d.depth < fuel) :
    texprToHol fuel tm σ used d.source = .ok (d.term σ) := by
  cases fuel with
  | zero => omega
  | succ _ => exact (term_forms used (by omega)).2


variable (ctx : VCContext) (caller : TFn) (dec : Option HolTerm) (pre : List FnPrecond)
  (binders extra : List (String × HolTy)) (path : List HolTerm)

private def Walks (term : TExpr → Except String HolTerm)
    (walk : List HolTerm → TExpr → Except String (List RawVC))
    (gs : List TGuardBranch) (goals : List HolTerm → List RawVC) :=
  ∀ acc path, ∃ finalPath,
    gs.foldlM (guardVCStep term walk) (acc, path) = .ok (acc ++ goals path, finalPath)

private theorem prepend_vcs {term : TExpr → Except String HolTerm}
    {walk : List HolTerm → TExpr → Except String (List RawVC)}
    {c b : TExpr} {gs : List TGuardBranch} {p : HolTerm} {cs bs rest : List HolTerm → List RawVC}
    (hc : term c = .ok p) (cg : ∀ path, walk path c = .ok (cs path))
    (bg : ∀ path, walk path b = .ok (bs path)) (later : Walks term walk gs rest) :
    Walks term walk (⟨some c, b⟩ :: gs)
      (fun path => cs path ++ bs (path ++ [p]) ++ rest (path ++ [.not p])) := by
  intro acc path
  obtain ⟨last, hl⟩ := later (acc ++ cs path ++ bs (path ++ [p])) (path ++ [.not p])
  refine ⟨last, ?_⟩
  rw [List.foldlM_cons]
  simp only [guardVCStep, hc, cg, bg, bind, Except.bind, pure, Except.pure] at hl ⊢
  rw [hl]
  simp [List.append_assoc]

private theorem vc_step {gs : List TGuardBranch} (sp : Span) {goals : List HolTerm → List RawVC}
    (ok : checkGuardsExhaustive gs = .ok ())
    (fold : Walks (texprToHol 128 tm σ (binders.map Prod.fst))
      (collectExprVCsAux ctx fuel tm caller dec pre σ binders extra) gs goals) :
    collectExprVCsAux ctx (fuel+1) tm caller dec pre σ binders extra path (.caseGuards gs .int sp) =
      .ok (goals path) := by
  change guardBlockVCs (texprToHol 128 tm σ (binders.map Prod.fst))
    (collectExprVCsAux ctx fuel tm caller dec pre σ binders extra) path gs = _
  obtain ⟨last, hl⟩ := fold [] path
  simp [guardBlockVCs, ok, hl, bind, Except.bind, pure, Except.pure]

private theorem vc_forms (strict : ctx.emitTrapVcs = true) (h : d.depth ≤ fuel) (ht : d.depth ≤ 128) :
    Walks (texprToHol 128 tm σ (binders.map Prod.fst))
      (collectExprVCsAux ctx fuel tm caller dec pre σ binders extra) d.arms
      (fun p => d.goals σ extra p) ∧
    ∀ p, collectExprVCsAux ctx (fuel+1) tm caller dec pre σ binders extra p d.source = .ok (d.goals σ extra p) := by
  induction d generalizing fuel with
  | leaf e =>
    change e.depth ≤ fuel at h
    refine ⟨?_, fun path => HolChecked.goals_generated ctx caller dec pre binders extra path (e := e)
      strict (by omega) ht⟩
    intro acc path
    refine ⟨path, ?_⟩
    have hg := HolChecked.goals_generated ctx caller dec pre binders extra path (tm := tm) (σ := σ) strict h ht
    simp [Decision.arms, Decision.code, List.foldlM, guardVCStep, hg, Decision.goals, pure, Except.pure]; rfl
  | arm t y n sp iy ino =>
    simp only [Decision.depth] at h ht
    have yes : ∀ p, collectExprVCsAux ctx fuel tm caller dec pre σ binders extra p y.source =
        .ok (y.goals σ extra p) := by
      cases fuel
      · omega
      · exact (iy (by omega) (by omega)).2
    have hg := prepend_vcs (Test.term_generated (t := t) (by omega) (binders.map Prod.fst))
      (fun p => Test.goals_generated ctx caller dec pre binders extra p (t := t) strict (by omega) (by omega))
      yes (ino (by omega) (by omega)).1
    exact ⟨hg, fun p => vc_step ctx caller dec pre binders extra p sp (complete (.arm t y n sp)) hg⟩

/-- The forward fold checks each condition on the incoming path, its body
    under the positive test and all later arms under the negative test. -/
theorem Decision.goals_generated (strict : ctx.emitTrapVcs = true) (h : d.depth < fuel) (ht : d.depth ≤ 128) :
    collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path d.source = .ok (d.goals σ extra path) := by
  cases fuel with
  | zero => omega
  | succ n => exact (vc_forms ctx caller dec pre binders extra strict (by omega) ht).2 path

variable {env locals : ValEnv} {p : CoreProgram} {adts : List HolAdtDef}
  {roots : List (String × HolTy)} {L : Layout p adts}

/-- Evaluate a nested HOL conditional, using mathematical integers. -/
def result (env : ValEnv) : HolTerm → Option Int
  | .ite c yes no => do if ← truth env c then result env yes else result env no
  | e => number env e

private theorem result_of_number {t : HolTerm} {n : Int} (h : number env t = some n) : result env t = some n := by
  cases t <;> first | exact h | contradiction

theorem Decision.sound (inputs : Inputs L env roots) (bound : d.Bound adts roots env locals σ)
    (onPath : OnPath env path) (valid : Valid env (d.goals σ extra path)) :
    ∃ n, result env (d.term σ) = some n ∧ d.run locals = .ok (.int n) ∧ inI64Range n := by
  induction d generalizing path with
  | leaf e =>
    obtain ⟨v, h, rest⟩ := calc_sound extra path inputs bound onPath valid
    exact ⟨v, result_of_number h, rest⟩
  | arm t y n sp iy ino =>
    simp only [Decision.goals, valid_append] at valid
    obtain ⟨b, h, hr⟩ := Test.sound extra path inputs bound.1 onPath valid.1.1
    have hp := path_extend path onPath h
    cases b
    · simp only [Decision.term, result, h, Decision.run, hr]
      exact ino _ bound.2.2 hp valid.2
    · simp only [Decision.term, result, h, Decision.run, hr]
      exact iy _ bound.2.1 hp valid.1.2

/-- Correspondence for the production translations, not a reimplementation
    of path generation. Only obligations whose hypotheses hold are needed.
    Assumes typed inputs, alias agreement and semantic VC validity, **not**
    that all expressions are safe or that the expected branch was taken. -/
theorem export_sound (strict : ctx.emitTrapVcs = true) (depth : d.depth ≤ 128)
    (inputs : Inputs L env roots) (bound : d.Bound adts roots env locals σ)
    (onPath : OnPath env path) {term : HolTerm} {raw : List RawVC}
    (translated : texprToHol 256 tm σ (binders.map Prod.fst) d.source = .ok term)
    (generated : collectExprVCsAux ctx 512 tm caller dec pre σ binders extra path d.source = .ok raw)
    (valid : Valid env (raw.map (RawVC.withEntryFields adts roots))) :
    ∃ n, result env term = some n ∧ d.run locals = .ok (.int n) ∧ inI64Range n := by
  rw [Decision.term_generated _ (by omega)] at translated
  rw [Decision.goals_generated ctx caller dec pre binders extra path strict (by omega) depth] at generated
  cases translated
  cases generated
  exact Decision.sound extra path inputs bound onPath (valid_of_entry inputs valid)

end Xylem.Proofs.Core.HolGuards
