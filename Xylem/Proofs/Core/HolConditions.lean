import Xylem.Proofs.Core.HolChecked

namespace Xylem.Proofs.Core.HolConditions
open Xylem.Core Xylem.Proofs.Core.HolEntry Xylem.Proofs.Core.HolChecked

/-! Conditions can themselves trap. A right operand's checks are conditional
    on the *computed* left value; checks on the left cannot use that value. -/

inductive Cmp where | eq | neq | lt | le | gt | ge

def Cmp.op : Cmp → BinOp
  | .eq => .eq | .neq => .neq | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

def Cmp.term : Cmp → HolTerm → HolTerm → HolTerm
  | .eq => .eq | .neq => .neq | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

private def invert : EvalResult → EvalResult
  | .ok v => evalUnary .not v .bool
  | err => err

-- Lowering implements != by negating the equality test.
private def compareVals (a b : Val) : Cmp → EvalResult
  | .eq => evalBinary .eqInt a b
  | .neq => invert (evalBinary .eqInt a b)
  | .lt => evalBinary .lt a b
  | .le => evalBinary .le a b
  | .gt => evalBinary .gt a b
  | .ge => evalBinary .ge a b

private def compareResults (op : Cmp) : EvalResult → EvalResult → EvalResult
  | .ok a, .ok b => compareVals a b op
  | .ok _, err => err
  | err, _ => err

/-- `pass` is the left value that requires evaluating the right side:
    true for `&&`, false for `||`. -/
inductive Test where
  | lit (b : Bool) (sp : Span)
  | cmp (op : Cmp) (l r : Calc) (sp : Span)
  | neg (p : Test) (sp : Span)
  | short (pass : Bool) (l r : Test) (sp : Span)

def Test.depth : Test → Nat
  | .lit .. => 1
  | .cmp _ l r _ => max l.depth r.depth + 1
  | .neg p _ => p.depth + 1
  | .short _ l r _ => max l.depth r.depth + 1

def Test.source : Test → TExpr
  | .lit b sp => .boolLit b sp
  | .cmp op l r sp => .binary op.op l.source r.source .int .bool sp
  | .neg p sp => .unary .not p.source .bool sp
  | .short pass l r sp => .binary (if pass then .and else .or) l.source r.source .bool .bool sp

def Test.term (σ : Aliases) : Test → HolTerm
  | .lit b _ => .boolLit b
  | .cmp op l r _ => op.term (l.term σ) (r.term σ)
  | .neg p _ => .not (p.term σ)
  | .short pass l r _ => (if pass then HolTerm.and else HolTerm.or) (l.term σ) (r.term σ)

def assumeValue (pass : Bool) (t : HolTerm) := if pass then t else HolTerm.not t

def Test.goals (σ : Aliases) (extra : List (String × HolTy)) (path : List HolTerm) : Test → List RawVC
  | .lit .. => []
  | .cmp _ l r _ => l.goals σ extra path ++ r.goals σ extra path
  | .neg p _ => p.goals σ extra path
  | .short pass l r _ => l.goals σ extra path ++ r.goals σ extra (path ++ [assumeValue pass (l.term σ)])

def Test.Bound (adts : List HolAdtDef) (roots : List (String × HolTy)) (env locals : ValEnv)
    (σ : Aliases) : Test → Prop
  | .lit .. => True
  | .cmp _ l r _ => l.Bound adts roots env locals σ ∧ r.Bound adts roots env locals σ
  | .neg p _ => p.Bound adts roots env locals σ
  | .short _ l r _ => l.Bound adts roots env locals σ ∧ r.Bound adts roots env locals σ

def Test.run (locals : ValEnv) : Test → EvalResult
  | .lit b _ => .ok (.bool b)
  | .cmp op l r _ => compareResults op (l.run locals) (r.run locals)
  | .neg p _ => invert (p.run locals)
  | .short pass l r _ =>
    match l.run locals with
    | .ok (.bool b) => if b == pass then r.run locals else .ok (.bool b)
    | .ok _ => .internalError "non-Bool condition"
    | err => err

variable {σ : Aliases} {tm : TModule} {fuel : Nat} {t : Test}

private theorem cmp_term (op : Cmp) (l r : TExpr) (sp : Span) (used : List String) :
    texprToHol (fuel+1) tm σ used (.binary op.op l r .int .bool sp) =
      (do let a ← texprToHol fuel tm σ used l
          let b ← texprToHol fuel tm σ used r
          return op.term a b) := by cases op <;> rfl

private theorem short_term (pass : Bool) (l r : TExpr) (sp : Span) (used : List String) :
    texprToHol (fuel+1) tm σ used (.binary (if pass then .and else .or) l r .bool .bool sp) =
      (do let a ← texprToHol fuel tm σ used l
          let b ← texprToHol fuel tm σ used r
          return (if pass then HolTerm.and else HolTerm.or) a b) := by cases pass <;> rfl

theorem Test.term_generated (h : t.depth ≤ fuel) (used : List String) :
    texprToHol fuel tm σ used t.source = .ok (t.term σ) := by
  induction t generalizing fuel <;> simp only [Test.depth] at h <;> cases fuel <;> try omega
  case lit.succ => rfl
  case cmp.succ op l r sp n =>
    rw [Test.source, cmp_term, HolChecked.term_generated (e := l) (by omega),
      HolChecked.term_generated (e := r) (by omega)]
    rfl
  case neg.succ p sp ih n =>
    change (do let h ← texprToHol n tm σ used p.source; pure (HolTerm.not h)) = Except.ok _
    rw [ih (by omega)]; rfl
  case short.succ pass l r sp il ir n =>
    rw [Test.source, short_term, il (by omega), ir (by omega)]; rfl

variable (ctx : VCContext) (caller : TFn) (dec : Option HolTerm) (pre : List FnPrecond)
  (binders extra : List (String × HolTy)) (path : List HolTerm)

private theorem cmp_vcs (strict : ctx.emitTrapVcs = true) (op : Cmp) (l r : TExpr) (sp : Span) :
    collectExprVCsAux ctx (fuel+1) tm caller dec pre σ binders extra path (.binary op.op l r .int .bool sp) =
      (do let ls ← collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path l
          let rs ← collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path r
          let _ ← texprToHol 128 tm σ (binders.map Prod.fst) l
          let _ ← texprToHol 128 tm σ (binders.map Prod.fst) r
          return ls ++ rs ++ []) := by
  rcases ctx with ⟨⟨emit, opts⟩, rest⟩
  cases emit
  · contradiction
  cases op <;> rfl

private theorem short_vcs (pass : Bool) (l r : TExpr) (sp : Span) :
    collectExprVCsAux ctx (fuel+1) tm caller dec pre σ binders extra path
      (.binary (if pass then .and else .or) l r .bool .bool sp) =
      (do let ls ← collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path l
          let a ← texprToHol 128 tm σ (binders.map Prod.fst) l
          let rs ← collectExprVCsAux ctx fuel tm caller dec pre σ binders extra (path ++ [assumeValue pass a]) r
          return ls ++ rs) := by cases pass <;> rfl

private theorem neg_vcs (strict : ctx.emitTrapVcs = true) (p : TExpr) (sp : Span) :
    collectExprVCsAux ctx (fuel+1) tm caller dec pre σ binders extra path (.unary .not p .bool sp) =
      (collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path p >>= Except.ok) := by
  rcases ctx with ⟨⟨emit, opts⟩, rest⟩
  cases emit
  · contradiction
  rfl

theorem Test.goals_generated (strict : ctx.emitTrapVcs = true) (h : t.depth ≤ fuel) (ht : t.depth ≤ 128) :
    collectExprVCsAux ctx fuel tm caller dec pre σ binders extra path t.source = .ok (t.goals σ extra path) := by
  induction t generalizing fuel path <;> simp only [Test.depth] at h ht <;> cases fuel <;> try omega
  case lit.succ => rfl
  case cmp.succ op l r sp n =>
    rw [Test.source, cmp_vcs ctx caller dec pre binders extra path strict,
      HolChecked.goals_generated ctx caller dec pre binders extra path (e := l) strict (by omega) (by omega),
      HolChecked.goals_generated ctx caller dec pre binders extra path (e := r) strict (by omega) (by omega),
      HolChecked.term_generated (e := l) (by omega), HolChecked.term_generated (e := r) (by omega)]
    simp [bind, Except.bind, Test.goals, pure, Except.pure]
  case neg.succ p sp ih n =>
    rw [Test.source, neg_vcs ctx caller dec pre binders extra path strict, ih _ (by omega) (by omega)]; rfl
  case short.succ pass l r sp il ir n =>
    rw [Test.source, short_vcs, il _ (by omega) (by omega), Test.term_generated (t := l) (by omega)]
    simp only [bind, Except.bind, ir (fuel := n) _ (by omega) (by omega)]
    rfl

variable {env locals : ValEnv} {p : CoreProgram} {adts : List HolAdtDef}
  {roots : List (String × HolTy)} {L : Layout p adts}

theorem path_extend {b : Bool} {a : HolTerm} (hp : OnPath env path) (ha : truth env a = some b) :
    OnPath env (path ++ [assumeValue b a]) := by
  simp only [OnPath, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨hp, by cases b <;> simp [assumeValue, Holds, truth, ha]⟩

private theorem cmp_sound (op : Cmp) {l r : HolTerm} {m n : Int}
    (hl : number env l = some m) (hr : number env r = some n) :
    ∃ b, truth env (op.term l r) = some b ∧ compareVals (.int m) (.int n) op = .ok (.bool b) := by
  cases op <;> refine ⟨_, ?_, rfl⟩ <;> simp [Cmp.term, HolTerm.neq, HolTerm.ge, HolTerm.gt, truth, hl, hr]

theorem Test.sound (inputs : Inputs L env roots) (bound : t.Bound adts roots env locals σ)
    (onPath : OnPath env path) (valid : Valid env (t.goals σ extra path)) :
    ∃ b, truth env (t.term σ) = some b ∧ t.run locals = .ok (.bool b) := by
  induction t generalizing path with
  | lit b sp => exact ⟨b, rfl, rfl⟩
  | cmp op l r sp =>
    rw [Test.goals, valid_append] at valid
    obtain ⟨_, hl, rl, _⟩ := calc_sound extra path inputs bound.1 onPath valid.1
    obtain ⟨_, hr, rr, _⟩ := calc_sound extra path inputs bound.2 onPath valid.2
    rw [Test.run, rl, rr]
    exact cmp_sound op hl hr
  | neg p sp ih =>
    obtain ⟨b, h, r⟩ := ih path bound onPath valid
    exact ⟨!b, by simp [Test.term, truth, h], by rw [Test.run, r]; rfl⟩
  | short pass l r sp il ir =>
    rw [Test.goals, valid_append] at valid
    obtain ⟨b, h, run⟩ := il path bound.1 onPath valid.1
    by_cases reach : b = pass
    · subst b
      obtain ⟨v, hv, rv⟩ := ir _ bound.2 (path_extend path onPath h) valid.2
      exact ⟨v, by cases pass <;> simp [Test.term, truth, h, hv], by simp [Test.run, run, rv]⟩
    · exact ⟨b, by cases b <;> cases pass <;> first | contradiction | simp [Test.term, truth, h],
        by simp [Test.run, run, reach]⟩

end Xylem.Proofs.Core.HolConditions
