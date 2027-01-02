import Xylem.Proofs.Core.GuardLower

namespace Xylem.Proofs.Core.GuardIncrement
open Xylem.Core Xylem.Proofs.Core.HolEntry Xylem.Proofs.Core.HolChecked
open Xylem.Proofs.Core.HolConditions Xylem.Proofs.Core.HolGuards Xylem.Proofs.Core.GuardLower

/-! A worked instance. No assumed preservation for the arithmetic or tests,
    no assumed VC validity, and no excluded boundary input. The assumed
    context is the one-parameter typed body before drop/reuse passes. -/

def increment (sp : Span) : Decision :=
  let x := Calc.localInt "x" sp
  .arm (.cmp .ge x (.lit i64Max sp) sp) (.leaf x)
    (.leaf (.bin .add x (.lit 1 sp) sp)) sp

private def args (x : Int) : ValEnv := [("x", .int x)]
private def roots : List (String × HolTy) := [("x", .int)]
private def context (p : CoreProgram) (pc : ProgramCtx) (ids : ContainerIds) (x : Int) : Context :=
  ⟨p, ids, [("u_x", .int x)], pc, [], [], [("x", "u_x", .int)]⟩

private def integers (p : CoreProgram) : Layout p [] where
  related ty ht := ty = .int ∧ ht = .int
  int := fun h => h.1
  byte := fun h => by cases h.2
  float := fun h => by cases h.2
  float32 := fun h => by cases h.2
  record := fun h g => by rw [h.2] at g; contradiction

variable {p : CoreProgram} {pc : ProgramCtx} {ids : ContainerIds} {sp : Span} {x : Int}

private theorem input (hx : inI64Range x) : Inputs (integers p) (args x) roots := by
  intro name ht found
  by_cases eq : name = "x"
  · subst name
    cases found
    exact ⟨.int, .int x, ⟨rfl, rfl⟩, .int x hx, rfl⟩
  · simp [roots, List.lookup, show (name == "x") = false by simp [eq]] at found

private theorem lookup {vs} (env : GuardEnv (context p pc ids x).initial vs) :
    lookupVal "u_x" vs = some (.int x) := by
  induction env with
  | start => rfl
  | more st b _ ih =>
    have h : (freshName "_g" st).1 ≠ "u_x" := by
      intro he
      have lists := congrArg String.toList he
      change ("_g_" ++ toString st.nextTemp).toList = _ at lists
      rw [String.toList_append] at lists
      have clash := congrArg List.head? lists
      change some '_' = some 'u' at clash
      contradiction
    simp [lookupVal, h, ih]

private theorem ready : Prepared (context p pc ids x) (args x) (increment sp) := by
  unfold increment
  refine ⟨?_, ?_, ?_⟩
  · intro fuel st e next v lower ok vs env
    cases fuel with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => contradiction
      | succ k =>
        change Except.ok (CoreExpr.binary .ge (.var "u_x" .int) (.intLit i64Max) .bool, st) = _ at lower
        cases lower
        cases ok
        refine ⟨1, ?_⟩
        simp only [evalExpr, evalAtom, lookup env]
        rfl
  · intro fuel st e next v lower ok vs env
    cases fuel with
    | zero => contradiction
    | succ k =>
      change Except.ok (CoreExpr.atom (.var "u_x" .int), st) = _ at lower
      cases lower
      cases ok
      refine ⟨1, ?_⟩
      simp only [evalExpr, evalAtom, lookup env]
      rfl
  · intro fuel st e next v lower ok vs env
    cases fuel with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => contradiction
      | succ k =>
        change Except.ok (CoreExpr.binary .add (.var "u_x" .int) (.intLit 1) .int, st) = _ at lower
        cases lower
        change evalBinary .add (.int x) (.int 1) = .ok v at ok
        refine ⟨1, ?_⟩
        simp only [evalExpr, evalAtom, lookup env, ok]
        rfl

private theorem valid (hx : inI64Range x) : Valid (args x) ((increment sp).goals [] [] []) := by
  intro g hg path
  simp [increment, Decision.goals, Test.goals, Calc.goals] at hg
  subst g
  have readX : number (args x) (observe [] "x") = some x := rfl
  simp [OnPath, Test.term, Cmp.term, HolTerm.ge, Calc.term, Holds, truth, readX,
    show number (args x) (.intLit i64Max) = some i64Max from rfl] at path
  change Holds (args x) (.inI64 (.add (observe [] "x") (.intLit 1)))
  rw [HolTerm.inI64, holds_and]
  simp [Holds, truth, number, observe, HolEntry.read, args, lookupVal, unbox]
  simp [inI64Range] at hx
  omega


/-- At `x = max` the final arm would trap. For *every* machine input the
    generated obligation is valid, translation and lowering succeed, and the
    actual IR evaluator and HOL conditional both give the saturated answer. -/
theorem saturates (p : CoreProgram) (pc : ProgramCtx) (ids : ContainerIds) (st : MonoState)
    (ctx : VCContext) (tm : TModule) (caller : TFn) (sp : Span)
    (strict : ctx.emitTrapVcs = true) (hx : inI64Range x) :
    let d := increment sp
    let c := context p pc ids x
    let answer := if x ≥ i64Max then x else x + 1
    ∃ term raw e next k,
      texprToHol 256 tm [] ["x"] d.source = .ok term ∧
      collectExprVCsAux ctx 512 tm caller none [] [] roots [] [] d.source = .ok raw ∧
      Valid (args x) (raw.map (RawVC.withEntryFields [] roots)) ∧
      c.lower 3 d.source st = .ok (e, next) ∧
      result (args x) term = some answer ∧
      evalExpr k p ids c.initial e = .ok ids (.int answer) := by
  intro d c answer
  have hd : d.depth ≤ 128 := by change 2 ≤ 128; decide
  have translated := Decision.term_generated (tm := tm) (σ := []) (d := d) (fuel := 256)
    (roots.map Prod.fst) (by omega)
  have generated := Decision.goals_generated ctx caller none [] roots [] [] (tm := tm) (σ := [])
    (d := d) (fuel := 512) strict (by omega) hd
  have bound : d.Bound [] roots (args x) (args x) [] := by
    have localX : (Calc.localInt "x" sp).Bound [] roots (args x) (args x) [] :=
      ⟨rfl, .var "x" .int, rfl⟩
    exact ⟨⟨localX, by change inI64Range i64Max = true; decide⟩, localX, localX, by change inI64Range 1 = true; decide⟩
  have vs : Valid (args x) ((d.goals [] [] []).map (RawVC.withEntryFields [] roots)) := by
    intro g hg path
    obtain ⟨vc, hv, rfl⟩ := List.mem_map.mp hg
    apply valid hx vc hv
    exact (List.forall_mem_append.mp path).2
  have lower : c.lower 3 d.source st = .ok (lowerGuardChoice .int
      (.binary .ge (.var "u_x" .int) (.intLit i64Max) .bool) (.atom (.var "u_x" .int))
      (.binary .add (.var "u_x" .int) (.intLit 1) .int) st) := by rfl
  obtain ⟨n, k, math, eval, _⟩ := export_eval (c := c) strict hd (input hx) bound
    (by simp [OnPath]) translated generated vs ready lower
  have meaning : result (args x) (d.term []) = some answer := by
    change (if decide (i64Max ≤ x) then some x else some (x + 1)) = _
    simp [answer, ge_iff_le, apply_ite some]
  rw [meaning] at math
  cases math
  exact ⟨_, _, _, _, k, translated, generated, vs, lower, meaning, eval⟩

end Xylem.Proofs.Core.GuardIncrement
