import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Lowering from Typed AST (`TModule`) to explicitly typed ANF Core IR (`CoreProgram`).
- Alpha-renames all local bindings to globally unique names within each function.
- Desugars short-circuiting `&&`/`||` and `otherwise` guard chains into nested `caseBool`.
- Flattens nested subexpressions into ANF `letVal` bindings.
- Pure and total (zero `partial`).
-/

structure LowerError where
  span : Span
  message : String
  deriving Repr, BEq

private structure LowerState where
  nextTemp : Nat

private abbrev RenameEnv := List (String × String × Ty)

private def lookupRename (name : String) : RenameEnv -> Option (String × Ty)
  | [] => none
  | (orig, unique, ty) :: rest =>
    if orig == name then some (unique, ty) else lookupRename name rest

private def freshName (pfx : String) (st : LowerState) : String × LowerState :=
  (s!"{pfx}_{st.nextTemp}", { st with nextTemp := st.nextTemp + 1 })

private def resolveTy (sp : Span) (subst : List (Nat × InferTy)) (t : InferTy) :
    Except LowerError Ty :=
  match resolveInferTy sp subst t with
  | .ok ty => .ok ty
  | .error e => .error { span := e.span, message := e.message }

private def lowerBinOp (op : BinOp) (operandTy : Ty) (sp : Span) : Except LowerError CoreBinOp :=
  match op with
  | .add => .ok .add
  | .sub => .ok .sub
  | .mul => .ok .mul
  | .div => .ok .div
  | .mod => .ok .mod
  | .lt => .ok .lt
  | .le => .ok .le
  | .gt => .ok .gt
  | .ge => .ok .ge
  | .eq =>
    match operandTy with
    | .int => .ok .eqInt
    | .bool => .ok .eqBool
    | .unit => .ok .eqUnit
    | .fn _ _ => .error { span := sp, message := "cannot lower `==` on function type" }
  | .neq =>
    match operandTy with
    | .int => .ok .neqInt
    | .bool => .ok .neqBool
    | .unit => .ok .neqUnit
    | .fn _ _ => .error { span := sp, message := "cannot lower `!=` on function type" }
  | .and | .or | .pipe =>
    .error { span := sp, message := "internal error: operator should be desugared before CoreBinOp" }

private def lowerUnOp : UnOp -> CoreUnOp
  | .neg => .neg
  | .not => .not

private def lowerExpr (fuel : Nat) (subst : List (Nat × InferTy)) (env : RenameEnv)
    (e : TExpr) (st : LowerState) : Except LowerError (CoreExpr × LowerState) := do
  match fuel with
  | 0 => throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "internal lowering depth limit exceeded" }
  | fuel' + 1 =>
    let toAtom (sub : TExpr) (curSt : LowerState) :
        Except LowerError ((Atom × (CoreExpr -> CoreExpr)) × LowerState) := do
      let (coreSub, st1) <- lowerExpr fuel' subst env sub curSt
      match coreSub with
      | .atom a => return ((a, id), st1)
      | other =>
        let (tmp, st2) := freshName "_t" st1
        let t := other.ty
        return ((.var tmp t, fun k => .letVal tmp t other k), st2)

    let lowerGuards (gEnv : RenameEnv) (resTy : Ty) (gs : List TGuardBranch)
        (gSt : LowerState) : Except LowerError (CoreExpr × LowerState) := do
      match gs.reverse with
      | [] =>
        throw { span := Span.point { offset := 0, line := 1, col := 1 }, message := "internal error: empty guard block after typecheck" }
      | last :: earlier =>
        let (lastBody, st0) <- lowerExpr fuel' subst gEnv last.body gSt
        let mut acc := lastBody
        let mut curSt := st0
        for g in earlier do
          match g.cond with
          | none =>
            let (b, st1) <- lowerExpr fuel' subst gEnv g.body curSt
            acc := b
            curSt := st1
          | some condExpr =>
            let (coreCond, st1) <- lowerExpr fuel' subst gEnv condExpr curSt
            let (coreThen, st2) <- lowerExpr fuel' subst gEnv g.body st1
            match coreCond with
            | .atom a =>
              acc := .caseBool a coreThen acc resTy
              curSt := st2
            | other =>
              let (tmp, st3) := freshName "_g" st2
              acc := .letVal tmp .bool other (.caseBool (.var tmp .bool) coreThen acc resTy)
              curSt := st3
        return (acc, curSt)

    match e with
    | .intLit n _ => return (.atom (.intLit n), st)
    | .boolLit b _ => return (.atom (.boolLit b), st)
    | .unitLit _ => return (.atom .unitLit, st)
    | .localVar name _ sp =>
      match lookupRename name env with
      | some (uniq, ty) => return (.atom (.var uniq ty), st)
      | none => throw { span := sp, message := s!"internal lowering error: unbound local `{name}`" }
    | .topCall fnName args retTy sp =>
      let cRet <- resolveTy sp subst retTy
      let mut curSt := st
      let mut argAtoms : List Atom := []
      let mut wrap : CoreExpr -> CoreExpr := id
      for a in args do
        let ((atA, wA), st1) <- toAtom a curSt
        argAtoms := argAtoms ++ [atA]
        let prevWrap := wrap
        wrap := fun k => prevWrap (wA k)
        curSt := st1
      return (wrap (.call fnName argAtoms cRet), curSt)
    | .unary op arg ty sp =>
      let cTy <- resolveTy sp subst ty
      let ((aArg, wrap), st1) <- toAtom arg st
      return (wrap (.unary (lowerUnOp op) aArg cTy), st1)
    | .binary .and lhs rhs _ _ _ =>
      let ((aLhs, wrapL), st1) <- toAtom lhs st
      let (coreRhs, st2) <- lowerExpr fuel' subst env rhs st1
      return (wrapL (.caseBool aLhs coreRhs (.atom (.boolLit false)) .bool), st2)
    | .binary .or lhs rhs _ _ _ =>
      let ((aLhs, wrapL), st1) <- toAtom lhs st
      let (coreRhs, st2) <- lowerExpr fuel' subst env rhs st1
      return (wrapL (.caseBool aLhs (.atom (.boolLit true)) coreRhs .bool), st2)
    | .binary op lhs rhs operandTy resTy sp =>
      let cOpTy <- resolveTy sp subst operandTy
      let cResTy <- resolveTy sp subst resTy
      let cop <- lowerBinOp op cOpTy sp
      let ((aLhs, wrapL), st1) <- toAtom lhs st
      let ((aRhs, wrapR), st2) <- toAtom rhs st1
      return (wrapL (wrapR (.binary cop aLhs aRhs cResTy)), st2)
    | .letIn binds body _ _ =>
      let mut curEnv := env
      let mut curSt := st
      let mut wrappers : List (String × Ty × CoreExpr) := []
      for b in binds do
        let cTy <- resolveTy b.pat.span subst b.patTy
        let (coreRhs, st1) <- lowerExpr fuel' subst curEnv b.rhs curSt
        let (uniq, curEnv', st2) :=
          match b.pat with
          | .var orig _ =>
            let (u, s') := freshName orig st1
            (u, (orig, u, cTy) :: curEnv, s')
          | .wild _ | .unitLit _ | .boolLit _ _ | .intLit _ _ =>
            let (u, s') := freshName "_ign" st1
            (u, curEnv, s')
        wrappers := (uniq, cTy, coreRhs) :: wrappers
        curEnv := curEnv'
        curSt := st2
      let (coreBody, stEnd) <- lowerExpr fuel' subst curEnv body curSt
      let wrapped := wrappers.foldl (fun acc (u, ty, rhs) => .letVal u ty rhs acc) coreBody
      return (wrapped, stEnd)
    | .caseGuards guards resTy sp =>
      let cResTy <- resolveTy sp subst resTy
      lowerGuards env cResTy guards st
    | .caseOf scrut scrutTy arms resTy sp =>
      let cScrutTy <- resolveTy sp subst scrutTy
      let cResTy <- resolveTy sp subst resTy
      let ((aScrut, wrapScrut), st1) <- toAtom scrut st
      let lowerArmBody (arm : TCaseArm) (armEnv : RenameEnv) (s0 : LowerState) :
          Except LowerError (CoreExpr × LowerState) :=
        match arm.body with
        | some b => lowerExpr fuel' subst armEnv b s0
        | none => lowerGuards armEnv cResTy arm.guards s0
      let bindPatVar (pat : Pat) (s0 : LowerState) :
          (CoreExpr -> CoreExpr) × RenameEnv × LowerState :=
        match pat with
        | .var orig _ =>
          let (u, s1) := freshName orig s0
          (fun body => .letVal u cScrutTy (.atom aScrut) body, (orig, u, cScrutTy) :: env, s1)
        | _ => (id, env, s0)

      match cScrutTy with
      | .unit =>
        match arms with
        | arm :: _ =>
          let (bindWrap, armEnv, st2) := bindPatVar arm.pat st1
          let (body, st3) <- lowerArmBody arm armEnv st2
          return (wrapScrut (bindWrap body), st3)
        | [] => throw { span := sp, message := "internal error: empty `case` on `Unit`" }
      | .bool =>
        let mut onTrue? : Option CoreExpr := none
        let mut onFalse? : Option CoreExpr := none
        let mut curSt := st1
        for arm in arms do
          match arm.pat with
          | .boolLit true _ =>
            if onTrue?.isNone then
              let (b, s') <- lowerArmBody arm env curSt
              onTrue? := some b
              curSt := s'
          | .boolLit false _ =>
            if onFalse?.isNone then
              let (b, s') <- lowerArmBody arm env curSt
              onFalse? := some b
              curSt := s'
          | .wild _ | .var _ _ =>
            if onTrue?.isNone then
              let (bw, armEnv, s1) := bindPatVar arm.pat curSt
              let (b, s2) <- lowerArmBody arm armEnv s1
              onTrue? := some (bw b)
              curSt := s2
            if onFalse?.isNone then
              let (bw, armEnv, s1) := bindPatVar arm.pat curSt
              let (b, s2) <- lowerArmBody arm armEnv s1
              onFalse? := some (bw b)
              curSt := s2
          | _ => pure ()
        match onTrue?, onFalse? with
        | some onTrue, some onFalse =>
          return (wrapScrut (.caseBool aScrut onTrue onFalse cResTy), curSt)
        | _, _ =>
          throw { span := sp, message := "internal error: non-exhaustive `Bool` case in lowering" }
      | .int =>
        let mut litBranches : List (Int × CoreExpr) := []
        let mut defBranch? : Option CoreExpr := none
        let mut curSt := st1
        for arm in arms do
          if defBranch?.isNone then
            match arm.pat with
            | .intLit n _ =>
              let (b, s') <- lowerArmBody arm env curSt
              litBranches := litBranches ++ [(n, b)]
              curSt := s'
            | .wild _ | .var _ _ =>
              let (bw, armEnv, s1) := bindPatVar arm.pat curSt
              let (b, s2) <- lowerArmBody arm armEnv s1
              defBranch? := some (bw b)
              curSt := s2
            | _ => pure ()
        match defBranch? with
        | some defBranch =>
          return (wrapScrut (.caseInt aScrut litBranches defBranch cResTy), curSt)
        | none =>
          throw { span := sp, message := "internal error: missing catch-all arm on `Int` case" }
      | .fn _ _ =>
        throw { span := sp, message := "internal error: cannot lower `case` on function" }

def lowerModule (tm : TModule) : Except LowerError CoreProgram := do
  let mut coreFns : List CoreFn := []
  for f in tm.functions do
    let mut st : LowerState := { nextTemp := 0 }
    let mut env : RenameEnv := []
    let mut params : List (String × Ty) := []
    for (pat, ty) in f.params do
      match pat with
      | .var orig _ =>
        let (u, st') := freshName orig st
        st := st'
        env := (orig, u, ty) :: env
        params := params ++ [(u, ty)]
      | .wild _ | .unitLit _ | .boolLit _ _ | .intLit _ _ =>
        let (u, st') := freshName "_arg" st
        st := st'
        params := params ++ [(u, ty)]
    let (body, _) <- lowerExpr 2048 f.subst env f.body st
    coreFns := coreFns ++ [{
      name := f.name
      params := params
      retTy := f.retTy
      body := body
    }]
  return {
    layer := tm.layer
    moduleName := tm.name
    exports := tm.exports
    functions := coreFns
  }

end Xylem.Core
