import Xylem.Core.Ast
import Xylem.Core.CoreIr

namespace Xylem.Core

/-!
Hindley–Milner typechecker, exhaustiveness checker, unused-binding checker,
and compile-time typed-hole reporter for Xylem v1 (Milestone 1).
Pure and total (zero `partial`).
-/

structure TypeError where
  span : Span
  message : String
  deriving Repr, BEq

inductive InferTy where
  | tVar (id : Nat)
  | int
  | bool
  | unit
  | arrow (arg : InferTy) (ret : InferTy)
  deriving Repr, BEq

private abbrev Subst := List (Nat × InferTy)

private def lookupSubst (id : Nat) : Subst -> Option InferTy
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupSubst id rest

private def applySubstLoop (fuel : Nat) (s : Subst) (t : InferTy) : InferTy :=
  match fuel with
  | 0 => t
  | fuel' + 1 =>
    match t with
    | .tVar id =>
      match lookupSubst id s with
      | some t' => applySubstLoop fuel' s t'
      | none => .tVar id
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .arrow a b => .arrow (applySubstLoop fuel' s a) (applySubstLoop fuel' s b)

private def applySubst (s : Subst) (t : InferTy) : InferTy :=
  applySubstLoop (s.length + 16) s t

private def InferTy.render : InferTy -> String
  | .tVar id => s!"?t{id}"
  | .int => "Int"
  | .bool => "Bool"
  | .unit => "Unit"
  | .arrow a b =>
    let lhs := match a with
      | .arrow _ _ => s!"({a.render})"
      | _ => a.render
    s!"{lhs} -> {b.render}"

private def occursInLoop (fuel : Nat) (id : Nat) (s : Subst) (t : InferTy) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match applySubst s t with
    | .tVar id' => id == id'
    | .int | .bool | .unit => false
    | .arrow a b => occursInLoop fuel' id s a || occursInLoop fuel' id s b

private def unifyLoop (fuel : Nat) (sp : Span) (t1 t2 : InferTy) (s : Subst) :
    Except TypeError Subst :=
  match fuel with
  | 0 => .error { span := sp, message := "type unification depth limit exceeded" }
  | fuel' + 1 =>
    let a := applySubst s t1
    let b := applySubst s t2
    match a, b with
    | .int, .int => .ok s
    | .bool, .bool => .ok s
    | .unit, .unit => .ok s
    | .tVar i, .tVar j =>
      if i == j then .ok s else .ok ((i, .tVar j) :: s)
    | .tVar i, other =>
      if occursInLoop (s.length + 16) i s other then
        .error { span := sp, message := s!"infinite type: `{a.render}` occurs in `{other.render}`" }
      else
        .ok ((i, other) :: s)
    | other, .tVar j =>
      if occursInLoop (s.length + 16) j s other then
        .error { span := sp, message := s!"infinite type: `{b.render}` occurs in `{other.render}`" }
      else
        .ok ((j, other) :: s)
    | .arrow a1 r1, .arrow a2 r2 =>
      match unifyLoop fuel' sp a1 a2 s with
      | .error e => .error e
      | .ok s1 => unifyLoop fuel' sp r1 r2 s1
    | _, _ =>
      .error { span := sp, message := s!"type mismatch: expected `{a.render}`, got `{b.render}`" }

private def unify (sp : Span) (t1 t2 : InferTy) (s : Subst) : Except TypeError Subst :=
  unifyLoop 128 sp t1 t2 s

private def parseTyExprToInfer : TyExpr -> Except TypeError InferTy
  | .name "Int" _ => .ok .int
  | .name "Bool" _ => .ok .bool
  | .name "Unit" _ => .ok .unit
  | .name other sp =>
    .error { span := sp, message := s!"unknown type `{other}` (Milestone 1 supports `Int`, `Bool`, `Unit`)" }
  | .unit _ => .ok .unit
  | .arrow a b _ => do
    let ta <- parseTyExprToInfer a
    let tb <- parseTyExprToInfer b
    return .arrow ta tb

private def inferTyToConcrete (sp : Span) (s : Subst) (t : InferTy) : Except TypeError Ty :=
  let rec go (fuel : Nat) (ty : InferTy) : Except TypeError Ty :=
    match fuel with
    | 0 => .error { span := sp, message := "type resolution depth limit exceeded" }
    | fuel' + 1 =>
      match applySubst s ty with
      | .int => .ok .int
      | .bool => .ok .bool
      | .unit => .ok .unit
      | .tVar id =>
        .error { span := sp, message := s!"ambiguous unresolved type `?t{id}` (add a type annotation; polymorphic functions arrive in Milestone 2)" }
      | .arrow a b => do
        let ca <- go fuel' a
        let cb <- go fuel' b
        match cb with
        | .fn ps ret => return .fn (ca :: ps) ret
        | other => return .fn [ca] other
  go 128 t

private def splitArrows : InferTy -> List InferTy × InferTy
  | .arrow a b =>
    let (ps, r) := splitArrows b
    (a :: ps, r)
  | other => ([], other)

private def isIgnoredName (name : String) : Bool :=
  name.startsWith "_"

/-! Typed AST produced by TypeCheck and consumed by Lower. -/
mutual
  inductive TExpr where
    | intLit (val : Int) (span : Span)
    | boolLit (val : Bool) (span : Span)
    | unitLit (span : Span)
    | localVar (name : String) (ty : InferTy) (span : Span)
    | topCall (fnName : String) (args : List TExpr) (retTy : InferTy) (span : Span)
    | unary (op : UnOp) (arg : TExpr) (ty : InferTy) (span : Span)
    | binary (op : BinOp) (lhs : TExpr) (rhs : TExpr) (operandTy : InferTy) (resTy : InferTy) (span : Span)
    | letIn (binds : List TLetBind) (body : TExpr) (ty : InferTy) (span : Span)
    | caseOf (scrut : TExpr) (scrutTy : InferTy) (arms : List TCaseArm) (ty : InferTy) (span : Span)
    | caseGuards (guards : List TGuardBranch) (ty : InferTy) (span : Span)
    deriving Repr

  structure TLetBind where
    pat : Pat
    patTy : InferTy
    rhs : TExpr
    deriving Repr

  structure TGuardBranch where
    cond : Option TExpr
    body : TExpr
    deriving Repr

  structure TCaseArm where
    pat : Pat
    guards : List TGuardBranch
    body : Option TExpr
    deriving Repr
end

structure TFn where
  name : String
  params : List (Pat × Ty)
  retTy : Ty
  body : TExpr
  subst : Subst
  span : Span
  deriving Repr

structure TModule where
  layer : Layer
  name : String
  exports : List String
  functions : List TFn
  deriving Repr

private structure HoleRecord where
  label : Option String
  expected : InferTy
  env : List (String × InferTy)
  span : Span

private structure EqConstraint where
  ty : InferTy
  span : Span

private structure LocalBinding where
  id : Nat
  name : String
  ty : InferTy
  span : Span

private structure TCState where
  nextVar : Nat
  nextBindId : Nat
  subst : Subst
  usedBinds : List Nat
  holes : List HoleRecord
  eqChecks : List EqConstraint

private abbrev TCResult (α : Type) := Except TypeError (α × TCState)

private def freshTyVar (st : TCState) : InferTy × TCState :=
  (.tVar st.nextVar, { st with nextVar := st.nextVar + 1 })

private def freshBind (name : String) (ty : InferTy) (span : Span) (st : TCState) :
    LocalBinding × TCState :=
  ({ id := st.nextBindId, name := name, ty := ty, span := span },
   { st with nextBindId := st.nextBindId + 1 })

private def lookupLocal (name : String) : List LocalBinding -> Option LocalBinding
  | [] => none
  | b :: rest => if b.name == name then some b else lookupLocal name rest

private def lookupTop (name : String) : List (String × List InferTy × InferTy) ->
    Option (List InferTy × InferTy)
  | [] => none
  | (n, ps, r) :: rest => if n == name then some (ps, r) else lookupTop name rest

private def checkUnused (bindings : List LocalBinding) (st : TCState) : Except TypeError Unit := do
  for b in bindings do
    if !isIgnoredName b.name && !st.usedBinds.contains b.id then
      throw { span := b.span, message := s!"unused binding `{b.name}` (prefix with `_` to ignore)" }

private def checkIrrefutablePat (pat : Pat) (expectedTy : InferTy) (st : TCState) :
    TCResult (List LocalBinding) :=
  match pat with
  | .wild _ => .ok ([], st)
  | .var name sp =>
    let (b, st1) := freshBind name expectedTy sp st
    .ok ([b], st1)
  | .unitLit sp =>
    match unify sp expectedTy .unit st.subst with
    | .error e => .error e
    | .ok s' => .ok ([], { st with subst := s' })
  | .boolLit _ sp =>
    .error { span := sp, message := "refutable boolean pattern is not allowed in `let` or function parameter; use exhaustive `case`" }
  | .intLit _ sp =>
    .error { span := sp, message := "refutable integer pattern is not allowed in `let` or function parameter; use exhaustive `case`" }

private def checkCasePat (pat : Pat) (scrutTy : InferTy) (st : TCState) :
    TCResult (List LocalBinding) :=
  match pat with
  | .wild _ => .ok ([], st)
  | .var name sp =>
    let (b, st1) := freshBind name scrutTy sp st
    .ok ([b], st1)
  | .boolLit _ sp =>
    match unify sp scrutTy .bool st.subst with
    | .error e => .error e
    | .ok s' => .ok ([], { st with subst := s' })
  | .intLit _ sp =>
    match unify sp scrutTy .int st.subst with
    | .error e => .error e
    | .ok s' => .ok ([], { st with subst := s' })
  | .unitLit sp =>
    match unify sp scrutTy .unit st.subst with
    | .error e => .error e
    | .ok s' => .ok ([], { st with subst := s' })

private def collectAppSpine : Expr -> List Expr -> Expr × List Expr
  | .app f a _, acc => collectAppSpine f (a :: acc)
  | head, acc => (head, acc)

private def checkGuardExhaustiveness (guards : List GuardBranch) (span : Span) :
    Except TypeError Unit := do
  match guards with
  | [] => throw { span := span, message := "guard block must contain at least one branch" }
  | _ =>
    let rec walk : List GuardBranch -> Except TypeError Unit
      | [] => .ok ()
      | [last] =>
        match last.cond with
        | none => .ok ()
        | some _ =>
          throw { span := last.span, message := "guard block is not exhaustive: final branch must be `| otherwise -> ...`" }
      | g :: rest =>
        match g.cond with
        | none =>
          throw { span := g.span, message := "`otherwise` must be the final guard branch (subsequent guards are unreachable)" }
        | some _ => walk rest
    walk guards

private def checkCaseExhaustiveness (scrutTy : InferTy) (arms : List CaseArm) (span : Span) :
    Except TypeError Unit := do
  match scrutTy with
  | .bool =>
    let rec walkBool (seenTrue seenFalse seenCatchAll : Bool) : List CaseArm -> Except TypeError Unit
      | [] =>
        if seenCatchAll || (seenTrue && seenFalse) then .ok ()
        else if !seenTrue && !seenFalse then
          throw { span := span, message := "non-exhaustive `case` on `Bool`: missing `True` and `False`" }
        else if !seenTrue then
          throw { span := span, message := "non-exhaustive `case` on `Bool`: missing `True`" }
        else
          throw { span := span, message := "non-exhaustive `case` on `Bool`: missing `False`" }
      | arm :: rest =>
        if seenCatchAll then
          throw { span := arm.span, message := "unreachable `case` arm after catch-all pattern" }
        else
          match arm.pat with
          | .wild _ | .var _ _ => walkBool seenTrue seenFalse true rest
          | .boolLit true sp =>
            if seenTrue then throw { span := sp, message := "duplicate `True` pattern in `case`" }
            else walkBool true seenFalse false rest
          | .boolLit false sp =>
            if seenFalse then throw { span := sp, message := "duplicate `False` pattern in `case`" }
            else walkBool seenTrue true false rest
          | _ => throw { span := arm.span, message := "invalid pattern for `Bool` scrutinee" }
    walkBool false false false arms
  | .unit =>
    let rec walkUnit (seen : Bool) : List CaseArm -> Except TypeError Unit
      | [] =>
        if seen then .ok ()
        else throw { span := span, message := "non-exhaustive `case` on `Unit`: missing `()`" }
      | arm :: rest =>
        if seen then
          throw { span := arm.span, message := "unreachable `case` arm on `Unit`" }
        else
          match arm.pat with
          | .wild _ | .var _ _ | .unitLit _ => walkUnit true rest
          | _ => throw { span := arm.span, message := "invalid pattern for `Unit` scrutinee" }
    walkUnit false arms
  | .int =>
    let rec walkInt (seenLits : List Int) (seenCatchAll : Bool) : List CaseArm -> Except TypeError Unit
      | [] =>
        if seenCatchAll then .ok ()
        else throw { span := span, message := "non-exhaustive `case` on `Int`: a wildcard `_` or variable catch-all arm is required" }
      | arm :: rest =>
        if seenCatchAll then
          throw { span := arm.span, message := "unreachable `case` arm after catch-all pattern" }
        else
          match arm.pat with
          | .wild _ | .var _ _ => walkInt seenLits true rest
          | .intLit n sp =>
            if seenLits.contains n then
              throw { span := sp, message := s!"duplicate integer pattern `{n}` in `case`" }
            else
              walkInt (n :: seenLits) false rest
          | _ => throw { span := arm.span, message := "invalid pattern for `Int` scrutinee" }
    walkInt [] false arms
  | .arrow _ _ =>
    throw { span := span, message := "cannot pattern match on a function value" }
  | .tVar _ =>
    throw { span := span, message := "cannot determine scrutinee type for `case` exhaustiveness check" }

private def inferExpr (fuel : Nat) (tops : List (String × List InferTy × InferTy))
    (locals : List LocalBinding) (e : Expr) (st : TCState) :
    Except TypeError ((TExpr × InferTy) × TCState) := do
  match fuel with
  | 0 => throw { span := e.span, message := "internal typechecker recursion limit exceeded" }
  | fuel' + 1 =>
    match e with
    | .intLit n sp => return ((.intLit n sp, .int), st)
    | .boolLit b sp => return ((.boolLit b sp, .bool), st)
    | .unitLit sp => return ((.unitLit sp, .unit), st)
    | .hole lbl sp =>
      let (tv, st1) := freshTyVar st
      let envSnap := locals.map (fun b => (b.name, b.ty))
      let rec' : HoleRecord := { label := lbl, expected := tv, env := envSnap, span := sp }
      let st2 := { st1 with holes := rec' :: st1.holes }
      return ((.unitLit sp, tv), st2)
    | .var name sp =>
      match lookupLocal name locals with
      | some b =>
        let st1 := { st with usedBinds := b.id :: st.usedBinds }
        return ((.localVar name b.ty sp, b.ty), st1)
      | none =>
        match lookupTop name tops with
        | some ([], retTy) =>
          return ((.topCall name [] retTy sp, retTy), st)
        | some (ps, _) =>
          throw { span := sp, message := s!"function `{name}` requires {ps.length} argument(s) (Xylem has no implicit partial application)" }
        | none =>
          throw { span := sp, message := s!"unbound identifier `{name}`" }
    | .app _ _ sp =>
      let (head, args) := collectAppSpine e []
      match head with
      | .var fnName fnSp =>
        match lookupLocal fnName locals with
        | some _ =>
          throw { span := fnSp, message := s!"cannot call non-function local `{fnName}` (first-class lambdas arrive in Milestone 2)" }
        | none =>
          match lookupTop fnName tops with
          | none => throw { span := fnSp, message := s!"unbound function `{fnName}`" }
          | some (paramTys, retTy) =>
            if args.length != paramTys.length then
              throw { span := sp, message := s!"function `{fnName}` expects {paramTys.length} argument(s), got {args.length}" }
            let mut curSt := st
            let mut targs : List TExpr := []
            for (a, p) in args.zip paramTys do
              let ((ta, aTy), st1) <- inferExpr fuel' tops locals a curSt
              let s' <- unify a.span p aTy st1.subst
              curSt := { st1 with subst := s' }
              targs := targs ++ [ta]
            return ((.topCall fnName targs retTy sp, retTy), curSt)
      | _ =>
        throw { span := head.span, message := "call target must be a named function (Milestone 1)" }
    | .unary op arg sp =>
      let ((targ, argTy), st1) <- inferExpr fuel' tops locals arg st
      let reqTy := match op with | .neg => InferTy.int | .not => InferTy.bool
      let s' <- unify arg.span reqTy argTy st1.subst
      return ((.unary op targ reqTy sp, reqTy), { st1 with subst := s' })
    | .binary op lhs rhs sp =>
      let ((tlhs, lhsTy), st1) <- inferExpr fuel' tops locals lhs st
      let ((trhs, rhsTy), st2) <- inferExpr fuel' tops locals rhs st1
      match op with
      | .add | .sub | .mul | .div | .mod =>
        let s1 <- unify lhs.span .int lhsTy st2.subst
        let s2 <- unify rhs.span .int rhsTy s1
        return ((.binary op tlhs trhs .int .int sp, .int), { st2 with subst := s2 })
      | .lt | .le | .gt | .ge =>
        let s1 <- unify lhs.span .int lhsTy st2.subst
        let s2 <- unify rhs.span .int rhsTy s1
        return ((.binary op tlhs trhs .int .bool sp, .bool), { st2 with subst := s2 })
      | .and | .or =>
        let s1 <- unify lhs.span .bool lhsTy st2.subst
        let s2 <- unify rhs.span .bool rhsTy s1
        return ((.binary op tlhs trhs .bool .bool sp, .bool), { st2 with subst := s2 })
      | .eq | .neq =>
        let s1 <- unify sp lhsTy rhsTy st2.subst
        let eqC : EqConstraint := { ty := lhsTy, span := sp }
        let st3 := { st2 with subst := s1, eqChecks := eqC :: st2.eqChecks }
        return ((.binary op tlhs trhs lhsTy .bool sp, .bool), st3)
      | .pipe =>
        throw { span := sp, message := "internal error: `|>` was not desugared before typechecking" }
    | .letIn binds body sp =>
      let mut curLocals := locals
      let mut added : List LocalBinding := []
      let mut tbinds : List TLetBind := []
      let mut curSt := st
      for b in binds do
        let ((trhs, rhsTy), st1) <- inferExpr fuel' tops curLocals b.rhs curSt
        let (patBinds, st2) <- checkIrrefutablePat b.pat rhsTy st1
        curLocals := patBinds ++ curLocals
        added := patBinds ++ added
        tbinds := tbinds ++ [{ pat := b.pat, patTy := rhsTy, rhs := trhs }]
        curSt := st2
      let ((tbody, bodyTy), st2) <- inferExpr fuel' tops curLocals body curSt
      checkUnused added st2
      return ((.letIn tbinds tbody bodyTy sp, bodyTy), st2)
    | .caseGuards guards sp =>
      checkGuardExhaustiveness guards sp
      let (resTy, st0) := freshTyVar st
      let mut curSt := st0
      let mut tguards : List TGuardBranch := []
      for g in guards do
        let tcond <-
          match g.cond with
          | none => pure none
          | some c =>
            let ((tc, cTy), st1) <- inferExpr fuel' tops locals c curSt
            let s' <- unify c.span .bool cTy st1.subst
            curSt := { st1 with subst := s' }
            pure (some tc)
        let ((tbody, bTy), st2) <- inferExpr fuel' tops locals g.body curSt
        let s' <- unify g.body.span resTy bTy st2.subst
        curSt := { st2 with subst := s' }
        tguards := tguards ++ [{ cond := tcond, body := tbody }]
      return ((.caseGuards tguards resTy sp, resTy), curSt)
    | .caseOf scrut arms sp =>
      let ((tscrut, scrutTy), st0) <- inferExpr fuel' tops locals scrut st
      let (resTy, st1) := freshTyVar st0
      let mut curSt := st1
      let mut tarms : List TCaseArm := []
      for arm in arms do
        let (patBinds, st2) <- checkCasePat arm.pat scrutTy curSt
        curSt := st2
        let locals' := patBinds ++ locals
        match arm.body with
        | some bExpr =>
          let ((tbody, bTy), st3) <- inferExpr fuel' tops locals' bExpr curSt
          let s' <- unify bExpr.span resTy bTy st3.subst
          curSt := { st3 with subst := s' }
          checkUnused patBinds curSt
          tarms := tarms ++ [{ pat := arm.pat, guards := [], body := some tbody }]
        | none =>
          checkGuardExhaustiveness arm.guards arm.span
          let mut tguards : List TGuardBranch := []
          for g in arm.guards do
            let tcond <-
              match g.cond with
              | none => pure none
              | some c =>
                let ((tc, cTy), stG1) <- inferExpr fuel' tops locals' c curSt
                let s' <- unify c.span .bool cTy stG1.subst
                curSt := { stG1 with subst := s' }
                pure (some tc)
            let ((tbody, bTy), stG2) <- inferExpr fuel' tops locals' g.body curSt
            let s' <- unify g.body.span resTy bTy stG2.subst
            curSt := { stG2 with subst := s' }
            tguards := tguards ++ [{ cond := tcond, body := tbody }]
          checkUnused patBinds curSt
          tarms := tarms ++ [{ pat := arm.pat, guards := tguards, body := none }]
      let resolvedScrutTy := applySubst curSt.subst scrutTy
      checkCaseExhaustiveness resolvedScrutTy arms sp
      return ((.caseOf tscrut scrutTy tarms resTy sp, resTy), curSt)

private def formatHoleError (h : HoleRecord) (s : Subst) : TypeError :=
  let lblStr := match h.label with
    | none => "_?"
    | some l => s!"_?{l}"
  let expStr := (applySubst s h.expected).render
  let scopeLines :=
    if h.env.isEmpty then
      "  in scope: (none)"
    else
      let items := h.env.reverse.map (fun (n, t) => s!"    {n} : {(applySubst s t).render}")
      "  in scope:\n" ++ String.intercalate "\n" items
  { span := h.span
  , message := s!"typed hole `{lblStr}`\n  expected type: {expStr}\n{scopeLines}"
  }

private def checkEqConstraints (eqs : List EqConstraint) (s : Subst) : Except TypeError Unit := do
  for eqc in eqs do
    match applySubst s eqc.ty with
    | .int | .bool | .unit => pure ()
    | .arrow _ _ =>
      throw { span := eqc.span, message := "cannot compare function values with `==` or `!=` (does not satisfy `Eq`)" }
    | .tVar id =>
      throw { span := eqc.span, message := s!"ambiguous operand type `?t{id}` for `==` / `!=`" }

def typeCheckModule (m : Module) : Except TypeError TModule := do
  if m.layer == .ffi then
    throw { span := m.span, message := "`ffi` modules may only contain `foreign` declarations (implemented in Milestone 3)" }

  -- 1. Separate signatures and function definitions, checking duplicates.
  let mut sigs : List SigDecl := []
  let mut fns : List FnDecl := []
  for d in m.decls do
    match d with
    | .sig s =>
      if sigs.any (fun x => x.name == s.name) then
        throw { span := s.span, message := s!"duplicate type signature for `{s.name}`" }
      sigs := sigs ++ [s]
    | .fn f =>
      if fns.any (fun x => x.name == f.name) then
        throw { span := f.span, message := s!"duplicate definition of `{f.name}`" }
      fns := fns ++ [f]

  -- Check orphan signatures
  for s in sigs do
    if !fns.any (fun f => f.name == s.name) then
      throw { span := s.span, message := s!"type signature for `{s.name}` has no matching definition" }

  -- Check exports exist and have no duplicates
  let mut exportNames : List String := []
  for ex in m.exports do
    if exportNames.contains ex.name then
      throw { span := ex.span, message := s!"duplicate export `{ex.name}`" }
    if !fns.any (fun f => f.name == ex.name) then
      throw { span := ex.span, message := s!"exported name `{ex.name}` is not defined in module `{m.name}`" }
    exportNames := exportNames ++ [ex.name]

  -- 2. Build top-level function type environment (enforcing explicit signature requirements).
  let mut st : TCState := { nextVar := 0, nextBindId := 0, subst := [], usedBinds := [], holes := [], eqChecks := [] }
  let mut topEnv : List (String × List InferTy × InferTy) := []
  for f in fns do
    let sig? := sigs.find? (fun s => s.name == f.name)
    let isExported := exportNames.contains f.name
    match sig? with
    | some sig =>
      let fullTy <- parseTyExprToInfer sig.ty
      let (sigParams, sigRet) := splitArrows fullTy
      if sigParams.length != f.params.length then
        throw { span := f.span, message := s!"function `{f.name}` has {f.params.length} parameter(s), but its signature has {sigParams.length}" }
      topEnv := topEnv ++ [(f.name, sigParams, sigRet)]
    | none =>
      if m.layer == .core then
        throw { span := f.span, message := s!"explicit type signature required on `{f.name}` in `core` module" }
      if isExported then
        throw { span := f.span, message := s!"explicit type signature required on exported function `{f.name}`" }
      -- Private helper in `pure`/`shell`: allocate fresh HM type variables.
      let mut pTys : List InferTy := []
      for _ in f.params do
        let (tv, st') := freshTyVar st
        st := st'
        pTys := pTys ++ [tv]
      let (rTy, st') := freshTyVar st
      st := st'
      topEnv := topEnv ++ [(f.name, pTys, rTy)]

  -- 3. Typecheck each function body against the shared top-level environment.
  let mut rawChecked : List (FnDecl × List (Pat × InferTy) × InferTy × TExpr) := []
  for f in fns do
    let (paramTys, retTy) :=
      match lookupTop f.name topEnv with
      | some p => p
      | none => ([], .unit)
    -- Bind parameters & check duplicates + irrefutability
    let mut seenParamNames : List String := []
    let mut paramLocals : List LocalBinding := []
    let mut typedParams : List (Pat × InferTy) := []
    for (pat, pty) in f.params.zip paramTys do
      match pat with
      | .var pname psp =>
        if !isIgnoredName pname && seenParamNames.contains pname then
          throw { span := psp, message := s!"duplicate parameter name `{pname}` in `{f.name}`" }
        seenParamNames := pname :: seenParamNames
      | _ => pure ()
      let (pBinds, st') <- checkIrrefutablePat pat pty st
      st := st'
      paramLocals := pBinds ++ paramLocals
      typedParams := typedParams ++ [(pat, pty)]

    let ((tbody, bodyTy), st') <- inferExpr 2048 topEnv paramLocals f.body st
    st := st'
    let s' <- unify f.body.span retTy bodyTy st.subst
    st := { st with subst := s' }
    checkUnused paramLocals st
    rawChecked := rawChecked ++ [(f, typedParams, retTy, tbody)]

  -- 4. Report any compile-time typed holes with their final solved types.
  match st.holes.reverse with
  | h :: _ => throw (formatHoleError h st.subst)
  | [] => pure ()

  -- 5. Verify built-in `Eq` constraints.
  checkEqConstraints st.eqChecks st.subst

  -- 6. Resolve all top-level function signatures to concrete `Ty`.
  let mut finalFns : List TFn := []
  for (f, typedParams, retTy, tbody) in rawChecked do
    let mut cParams : List (Pat × Ty) := []
    for (pat, pty) in typedParams do
      let cp <- inferTyToConcrete pat.span st.subst pty
      cParams := cParams ++ [(pat, cp)]
    let cRet <- inferTyToConcrete f.span st.subst retTy
    finalFns := finalFns ++ [{
      name := f.name
      params := cParams
      retTy := cRet
      body := tbody
      subst := st.subst
      span := f.span
    }]

  return {
    layer := m.layer
    name := m.name
    exports := exportNames
    functions := finalFns
  }

def resolveInferTy (sp : Span) (s : Subst) (t : InferTy) : Except TypeError Ty :=
  inferTyToConcrete sp s t

end Xylem.Core
