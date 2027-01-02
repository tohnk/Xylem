import Xylem.Core.Lower
import Xylem.Proofs.Core.HolGuards

namespace Xylem.Proofs.Core.GuardLower
open Xylem.Core Xylem.Proofs.Core.HolEntry Xylem.Proofs.Core.HolChecked
open Xylem.Proofs.Core.HolConditions Xylem.Proofs.Core.HolGuards

/-!
Simulation of the actual `lowerExpr` guard block by `evalExpr`. This part
is modular in the lowering of individual tests and arithmetic leaves. An
untaken continuation only has to compile, not evaluate successfully.
-/

structure Context where
  program : CoreProgram
  ids : ContainerIds
  initial : ValEnv
  pctx : ProgramCtx
  subst : Subst
  tyMap : List (Nat × Ty)
  rename : RenameEnv

abbrev Context.lower (c : Context) (fuel : Nat) := lowerExpr fuel c.pctx c.subst c.tyMap c.rename

/-- Non-atomic tests leave `_g` temporaries in scope. Agreement on inputs
    must survive those bindings, not arbitrary changes to the environment. -/
inductive GuardEnv (base : ValEnv) : ValEnv → Prop
  | start : GuardEnv base base
  | more {vs} (st : MonoState) (b : Bool) : GuardEnv base vs →
      GuardEnv base (((freshName "_g" st).1, .bool b) :: vs)

def Runs (c : Context) (e : CoreExpr) (v : Val) :=
  ∀ vs, GuardEnv c.initial vs → ∃ k, evalExpr k c.program c.ids vs e = .ok c.ids v

variable {c : Context} {test yes no : CoreExpr} {v : Val} {b : Bool}

private theorem eval_atom {a : Atom} {vs : ValEnv} {k : Nat}
    (ok : evalExpr k c.program c.ids vs (.atom a) = .ok c.ids v) : evalAtom vs a = .ok v := by
  cases k with
  | zero => contradiction
  | succ _ =>
    rw [evalExpr] at ok
    cases h : evalAtom vs a <;> rw [h] at ok <;> cases ok
    rfl

private theorem choice (st : MonoState) (ty : Ty) (cond : Runs c test (.bool b))
    (taken : Runs c (if b then yes else no) v) : Runs c (lowerGuardChoice ty test yes no st).1 v := by
  intro vs env
  obtain ⟨i, ci⟩ := cond vs env
  unfold lowerGuardChoice
  split
  · have ha := eval_atom ci
    obtain ⟨j, tj⟩ := taken vs env
    refine ⟨j+1, ?_⟩
    cases b <;> rw [evalExpr, ha] <;> exact tj
  · obtain ⟨j, tj⟩ := taken _ (.more st b env)
    have ci' := evalExpr_budget_monotone (Nat.le_max_left i j) (by intro h; cases h) ci
    have tj' := evalExpr_budget_monotone (Nat.le_max_right i j) (by intro h; cases h) tj
    have ci'' := evalExpr_budget_monotone (Nat.le_succ _) (by intro h; cases h) ci'
    refine ⟨max i j + 2, ?_⟩
    rw [evalExpr, ci'']
    simp only [evalExpr, evalAtom, lookupVal, beq_self_eq_true, ↓reduceIte]
    cases b <;> exact tj'

/-- One step of the reverse lowering fold. In particular, the test consumes
    the state *after* compiling the false continuation. -/
private theorem lower_cons (lower : TExpr → MonoState → Except LowerError (CoreExpr × MonoState))
    (ty : Ty) (cond body : TExpr) (gs : List TGuardBranch) (nonempty : gs ≠ []) (st : MonoState) :
    lowerGuardBlock lower ty (⟨some cond, body⟩ :: gs) st =
      (do let (n, s) ← lowerGuardBlock lower ty gs st
          let (t, s') ← lower cond s
          let (y, s'') ← lower body s'
          return lowerGuardChoice ty t y n s'') := by
  unfold lowerGuardBlock
  rw [List.reverse_cons]
  cases hr : gs.reverse with
  | nil => exact False.elim (nonempty (List.reverse_eq_nil_iff.mp hr))
  | cons last earlier =>
    simp only [List.cons_append, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_assoc, bind_pure]

private theorem lower_case (c : Context) (gs : List TGuardBranch) (sp : Span) (fuel : Nat) (st : MonoState) :
    c.lower (fuel+1) (.caseGuards gs .int sp) st = lowerGuardBlock (c.lower fuel) .int gs st := by
  unfold Context.lower lowerExpr
  rfl

def Preserves (c : Context) (src : TExpr) (run : EvalResult) :=
  ∀ {fuel st e next v}, c.lower fuel src st = .ok (e, next) → run = .ok v → Runs c e v

def Prepared (c : Context) (locals : ValEnv) : Decision → Prop
  | .leaf e => Preserves c e.source (e.run locals)
  | .arm t y n _ => Preserves c t.source (t.run locals) ∧ Prepared c locals y ∧ Prepared c locals n

private theorem nonempty (d : Decision) : d.arms ≠ [] := by cases d <;> intro h <;> contradiction

private theorem taken {t : Test} {y n : Decision} {sp : Span} {locals : ValEnv}
    (h : (Decision.arm t y n sp).run locals = .ok v) :
    ∃ b, t.run locals = .ok (.bool b) ∧ (if b then y else n).run locals = .ok v := by
  rw [Decision.run] at h
  split at h
  · exact ⟨true, by assumption, h⟩
  · exact ⟨false, by assumption, h⟩
  · contradiction
  · rename_i noTrue noFalse noOK
    exact False.elim (noOK _ h)

variable {d : Decision} {locals : ValEnv}

private theorem unpack {α β : Type} {x : Except LowerError α} {f : α → Except LowerError β} {out : β}
    (h : (x >>= f) = .ok out) : ∃ a, x = .ok a ∧ f a = .ok out := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem both_forms (ready : Prepared c locals d) : Preserves c d.source (d.run locals) ∧
    ∀ {fuel st e next v}, lowerGuardBlock (c.lower fuel) .int d.arms st = .ok (e, next) →
      d.run locals = .ok v → Runs c e v := by
  induction d with
  | leaf a =>
    refine ⟨ready, ?_⟩
    intro fuel st e next v h eval
    change Preserves c a.source (a.run locals) at ready
    change (c.lower fuel a.source st >>= Except.ok) = .ok (e, next) at h
    cases he : c.lower fuel a.source st <;> rw [he] at h <;> cases h
    exact ready he eval
  | arm t y n sp iy ino =>
    obtain ⟨testOK, yOK, nOK⟩ := ready
    have block : ∀ {fuel st e next v}, lowerGuardBlock (c.lower fuel) .int (Decision.arm t y n sp).arms st =
        .ok (e, next) → (Decision.arm t y n sp).run locals = .ok v → Runs c e v := by
      intro fuel st e next v h eval
      change lowerGuardBlock (c.lower fuel) .int (⟨some t.source, y.source⟩ :: n.arms) st = _ at h
      rw [lower_cons _ _ _ _ _ (nonempty n)] at h
      obtain ⟨⟨ceN, s⟩, hn, h⟩ := unpack h
      obtain ⟨⟨ceT, s'⟩, ht, h⟩ := unpack h
      obtain ⟨⟨ceY, s''⟩, hy, h⟩ := unpack h
      obtain ⟨b, hb, hv⟩ := taken eval
      have hrun := choice (yes := ceY) (no := ceN) (v := v) s'' .int (testOK ht hb)
        (by cases b; exact (ino nOK).2 hn hv; exact (iy yOK).1 hy hv)
      have eq : lowerGuardChoice .int ceT ceY ceN s'' = (e, next) := Except.ok.inj h
      rw [eq] at hrun
      exact hrun
    refine ⟨?_, block⟩
    intro fuel st e next v h eval
    cases fuel with
    | zero => contradiction
    | succ k =>
      change c.lower (k+1) (.caseGuards (Decision.arm t y n sp).arms .int sp) st = _ at h
      rw [lower_case] at h
      exact block h eval

/-- From exported conditional and generated obligations to actual Core IR
    execution. `Prepared` requires preservation only for individual conditions
    and arithmetic leaves. The branching and order are proved here. -/
theorem export_eval {ctx : VCContext} {caller : TFn} {dec : Option HolTerm} {pre : List FnPrecond}
    {tm : TModule} {σ : Aliases} {binders extra roots : List (String × HolTy)} {path : List HolTerm}
    {env : ValEnv} {adts : List HolAdtDef} {L : Layout c.program adts}
    (strict : ctx.emitTrapVcs = true) (depth : d.depth ≤ 128)
    (inputs : Inputs L env roots) (bound : d.Bound adts roots env locals σ)
    (onPath : OnPath env path) {term : HolTerm} {raw : List RawVC}
    (translated : texprToHol 256 tm σ (binders.map Prod.fst) d.source = .ok term)
    (generated : collectExprVCsAux ctx 512 tm caller dec pre σ binders extra path d.source = .ok raw)
    (valid : Valid env (raw.map (RawVC.withEntryFields adts roots)))
    {fuel : Nat} {st next : MonoState} {e : CoreExpr} (ready : Prepared c locals d)
    (lowered : c.lower fuel d.source st = .ok (e, next)) :
    ∃ n k, result env term = some n ∧ evalExpr k c.program c.ids c.initial e = .ok c.ids (.int n) ∧ inI64Range n := by
  obtain ⟨n, hn, run, range⟩ := HolGuards.export_sound ctx caller dec pre binders extra path strict
    depth inputs bound onPath translated generated valid
  obtain ⟨k, h⟩ := (both_forms ready).1 lowered run _ .start
  exact ⟨n, k, hn, h, range⟩

end Xylem.Proofs.Core.GuardLower
