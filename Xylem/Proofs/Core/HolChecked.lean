import Xylem.Proofs.Core.HolEntry
import Xylem.Proofs.Core.HolKernel

namespace Xylem.Proofs.Core.HolChecked
open Xylem.Core Xylem.Proofs.Core.HolEntry

/-!
A first compositional bridge from the two **production** translators to the
interpreter's checked arithmetic. Embed a fragment in `TExpr` so terms can be
nested to arbitrary depth within the exporter's actual fuel limit. In particular,
proving a bound on the final result alone would not suffice.

We assume the caller's local environment agrees with the input observations
(e.g. a parameter, or a let-bound alias for a record projection). This is not
a proof about binding generation, all HOL inference, lowering, or LLVM.
-/

inductive Op where | add | sub | mul

def Op.syntaxOp : Op → BinOp | .add => .add | .sub => .sub | .mul => .mul
def Op.coreOp : Op → CoreBinOp | .add => .add | .sub => .sub | .mul => .mul
def Op.term : Op → HolTerm → HolTerm → HolTerm | .add => .add | .sub => .sub | .mul => .mul

inductive Calc where
  | lit (n : Int) (sp : Span)
  | localInt (x : String) (sp : Span)
  | bin (op : Op) (l r : Calc) (sp : Span)

abbrev Aliases := List (String × HolTerm)

def observe (σ : Aliases) (x : String) : HolTerm :=
  match σ.find? (fun (k, _) => k == x) with
  | some (_, t) => t
  | none => .var x .int

def Calc.source : Calc → TExpr
  | .lit n sp => .intLit n sp
  | .localInt x sp => .localVar x .int sp
  | .bin op l r sp => .binary op.syntaxOp l.source r.source .int .int sp

def Calc.depth : Calc → Nat
  | .lit .. | .localInt .. => 1
  | .bin _ l r _ => max l.depth r.depth + 1

def Calc.term (σ : Aliases) : Calc → HolTerm
  | .lit n _ => .intLit n
  | .localInt x _ => observe σ x
  | .bin op l r _ => op.term (l.term σ) (r.term σ)

def Calc.goals (σ : Aliases) (extra : List (String × HolTy)) (path : List HolTerm) : Calc → List RawVC
  | .lit .. | .localInt .. => []
  | .bin op l r sp => l.goals σ extra path ++ r.goals σ extra path ++
    [⟨"int_overflow", sp, extra, path, .inI64 (op.term (l.term σ) (r.term σ))⟩]

variable {σ : Aliases} {tm : TModule} {fuel : Nat} {e : Calc}

-- Isolate one step of each large recursive compiler definition. These
-- equalities also check the operation, type, trap condition and source span.
private theorem term_step (op : Op) (l r : TExpr) (sp : Span) (used : List String) :
    texprToHol (fuel+1) tm σ used (.binary op.syntaxOp l r .int .int sp) =
      (do let a ← texprToHol fuel tm σ used l
          let b ← texprToHol fuel tm σ used r
          return op.term a b) := by
  cases op <;> rfl

theorem term_generated (h : e.depth ≤ fuel) (used : List String) :
    texprToHol fuel tm σ used e.source = .ok (e.term σ) := by
  induction e generalizing fuel with
  | lit n sp => cases fuel <;> first | rfl | cases h
  | localInt x sp =>
    cases fuel with
    | zero => cases h
    | succ fuel =>
      change (match σ.find? (fun (k, _) => k == x) with
        | some (_, t) => Except.ok t | none => .ok (.var x .int)) = _
      simp only [Calc.term, observe]
      split <;> rfl
  | bin op l r sp il ir =>
    simp only [Calc.depth] at h
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Calc.source, term_step, il (by omega), ir (by omega)]
      rfl

variable (ctx : VCContext) (caller : TFn) (dec : Option HolTerm) (pre : List FnPrecond)
  (binders extra : List (String × HolTy)) (path : List HolTerm)

private theorem vc_step (strict : ctx.emitTrapVcs = true) (op : Op) (l r : TExpr) (sp : Span) :
    collectExprVCsAux ctx (fuel+1) tm caller dec pre σ binders extra path (.binary op.syntaxOp l r .int .int sp) =
      (do let ls ← collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path l
          let rs ← collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path r
          let a ← texprToHol 128 tm σ (binders.map Prod.fst) l
          let b ← texprToHol 128 tm σ (binders.map Prod.fst) r
          return ls ++ rs ++ [⟨"int_overflow", sp, extra, path, .inI64 (op.term a b)⟩]) := by
  rcases ctx with ⟨⟨emit, opts⟩, rest⟩
  cases emit
  · contradiction
  cases op <;> rfl

theorem goals_generated (strict : ctx.emitTrapVcs = true) (h : e.depth ≤ fuel) (ht : e.depth ≤ 128) :
    collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path e.source = .ok (e.goals σ extra path) := by
  induction e generalizing fuel with
  | lit n sp | localInt n sp => cases fuel <;> first | rfl | cases h
  | bin op l r sp il ir =>
    simp only [Calc.depth] at h ht
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Calc.source, vc_step ctx caller dec pre binders extra path strict, il (by omega) (by omega),
        ir (by omega) (by omega), term_generated (e := l) (by omega), term_generated (e := r) (by omega)]
      rfl

/-- Evaluation boundary: primitive arithmetic runs through the actual IR
    interpreter, not mathematical integer operations. Propagate child traps. -/
private def combine (op : Op) : EvalResult → EvalResult → EvalResult
  | .ok a, .ok b => evalBinary op.coreOp a b
  | .ok _, err => err
  | err, _ => err

def Calc.run (locals : ValEnv) : Calc → EvalResult
  | .lit n _ => .ok (.int n)
  | .localInt x _ => ((lookupVal x locals).map EvalResult.ok).getD (.internalError "missing local")
  | .bin op l r _ => combine op (l.run locals) (r.run locals)

variable {env locals : ValEnv} {p : CoreProgram} {adts : List HolAdtDef}
  {roots : List (String × HolTy)} {L : Layout p adts}

/-- Locals must denote the selected runtime observations, not arbitrary HOL
    computations. Literal bounds are the frontend's responsibility. -/
def Calc.Bound (adts : List HolAdtDef) (roots : List (String × HolTy)) (env locals : ValEnv)
    (σ : Aliases) : Calc → Prop
  | .lit n _ => inI64Range n
  | .localInt x _ => lookupVal x locals = read env (observe σ x) ∧
      ∃ hint, entryProjection? adts roots hint = some (observe σ x, .int)
  | .bin _ l r _ => l.Bound adts roots env locals σ ∧ r.Bound adts roots env locals σ

private def Agrees (env : ValEnv) (t : HolTerm) (result : EvalResult) :=
  ∃ n, number env t = some n ∧ result = .ok (.int n) ∧ inI64Range n

private theorem bounds {t : HolTerm} {n : Int} (h : Holds env (.inI64 t)) (hn : number env t = some n) :
    i64Min ≤ n ∧ n ≤ i64Max := by
  rw [HolTerm.inI64, holds_and] at h
  simpa [Holds, truth, hn, show number env (.intLit i64Min) = some i64Min from rfl,
    show number env (.intLit i64Max) = some i64Max from rfl] using h

private theorem step {op : Op} {a b : HolTerm} {x y : EvalResult}
    (left : Agrees env a x) (right : Agrees env b y) (safe : Holds env (.inI64 (op.term a b))) :
    Agrees env (op.term a b) (combine op x y) := by
  obtain ⟨m, hm, rfl, _⟩ := left
  obtain ⟨n, hn, rfl, _⟩ := right
  cases op with
  | add =>
    have eq : number env (.add a b) = some (m + n) := by simp [number, hm, hn]
    have h := bounds safe eq
    exact ⟨_, eq, congrArg liftIntResult (vc_int_add_no_trap h), decide_eq_true h⟩
  | sub =>
    have eq : number env (.sub a b) = some (m - n) := by simp [number, hm, hn]
    have h := bounds safe eq
    exact ⟨_, eq, congrArg liftIntResult (vc_int_sub_no_trap h), decide_eq_true h⟩
  | mul =>
    have eq : number env (.mul a b) = some (m * n) := by simp [number, hm, hn]
    have h := bounds safe eq
    exact ⟨_, eq, congrArg liftIntResult (vc_int_mul_no_trap h), decide_eq_true h⟩

private theorem tree_sound (inputs : Inputs L env roots) (bound : e.Bound adts roots env locals σ)
    (vcs : ∀ g ∈ e.goals σ extra path, Holds env g.prop) : Agrees env (e.term σ) (e.run locals) := by
  induction e with
  | lit n _ => exact ⟨n, rfl, rfl, bound⟩
  | localInt x _ =>
    obtain ⟨localEq, hint, hg⟩ := bound
    obtain ⟨ty, v, rel, hv, hr⟩ := entryProjection_sound inputs hg
    cases L.int rel
    cases hv with
    | int n h =>
      have readInt : read env (observe σ x) = some (.int n) := hr
      exact ⟨n, number_of_read readInt, by simp [Calc.run, localEq, readInt], h⟩
  | bin op l r sp il ir =>
    simp only [Calc.goals, List.forall_mem_append, List.forall_mem_singleton] at vcs
    exact step (il bound.1 vcs.1.1) (ir bound.2 vcs.1.2) vcs.2

abbrev OnPath (env : ValEnv) (path : List HolTerm) := ∀ h ∈ path, Holds env h

def Valid (env : ValEnv) (gs : List RawVC) :=
  ∀ g ∈ gs, OnPath env g.hyps → Holds env g.prop

theorem valid_append {a b : List RawVC} :
    Valid env (a ++ b) ↔ Valid env a ∧ Valid env b := List.forall_mem_append

theorem valid_of_entry (inputs : Inputs L env roots) {gs : List RawVC}
    (valid : Valid env (gs.map (RawVC.withEntryFields adts roots))) : Valid env gs := by
  intro g hg onPath
  apply valid _ (List.mem_map_of_mem hg)
  simp only [OnPath, RawVC.withEntryFields, List.forall_mem_append]
  exact ⟨entryFieldHyps_sound inputs _, onPath⟩

theorem calc_sound (inputs : Inputs L env roots) (bound : e.Bound adts roots env locals σ)
    (onPath : OnPath env path) (valid : Valid env (e.goals σ extra path)) :
    ∃ n, number env (e.term σ) = some n ∧ e.run locals = .ok (.int n) ∧ inI64Range n := by
  apply tree_sound extra path inputs bound
  intro g hg
  apply valid _ hg
  have hyps : g.hyps = path := by
    clear valid bound
    induction e with
    | lit | localInt => simp [Calc.goals] at hg
    | bin op l r sp il ir =>
      simp only [Calc.goals, List.mem_append, List.mem_singleton] at hg
      rcases hg with (h | h) | rfl
      · exact il h
      · exact ir h
      · rfl
  exact hyps ▸ onPath

/-- For every such typed tree, **if** the emitted raw obligations, including
    their generated entry-field assumptions, hold in this environment, the
    checked operations do not trap and return the exact exported integer.
    No correspondence with an untrusted solver result is assumed. -/
theorem export_sound (strict : ctx.emitTrapVcs = true) (depth : e.depth ≤ 128)
    (inputs : Inputs L env roots) (bound : e.Bound adts roots env locals σ)
    (onPath : ∀ h ∈ path, Holds env h)
    {term : HolTerm} {raw : List RawVC}
    (translated : texprToHol 128 tm σ (binders.map Prod.fst) e.source = .ok term)
    (generated : collectExprVCsAux ctx 512 tm caller dec pre σ binders extra path e.source = .ok raw)
    (valid : ∀ vc ∈ raw.map (RawVC.withEntryFields adts roots),
      (∀ h ∈ vc.hyps, Holds env h) → Holds env vc.prop) :
    ∃ n, number env term = some n ∧ e.run locals = .ok (.int n) ∧ inI64Range n := by
  rw [term_generated depth] at translated
  rw [goals_generated ctx caller dec pre binders extra path strict (by omega) depth] at generated
  cases translated
  cases generated
  exact calc_sound extra path inputs bound onPath (valid_of_entry inputs valid)

end Xylem.Proofs.Core.HolChecked
