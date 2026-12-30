import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Record updates that use up the field they replace: `{ e | name = String.append e.name "!" }`.

Reading `e.name` by value moves it out of `e`, which would leave no whole record to update. Such an
update is therefore treated as if it had been written by hand:

    let (Ent { name, hp }) = e
        name2 = String.append name "!"
    in Ent { name = name2, hp = hp }

so every field is a variable of its own while the new values are computed. The ownership checker and
the lowering both call `splitRecordUpdate?`, so they agree on when this applies. HOL export keeps the
update as written, since moves mean nothing there.

The variables are named after the place they stand for (`e.name`). No user variable can contain a
dot, so they capture nothing, and error messages can show them as they are.
-/

/-- What the new values of an update do with the record being updated. -/
structure UpdateScan where
  /-- A field is moved, or used by a lambda, which would otherwise take the whole record. -/
  takesField : Bool := false
  /-- The record is used other than through one of `fields`. -/
  usesWhole : Bool := false

/-- `v.f.g` as `["v", "f", "g"]`, unless it reads through a borrow on the way. -/
def TExpr.ownedPath? : TExpr -> Option (List String)
  | .localVar v _ _ => some [v]
  | .fieldAccess t false _ _ f _ _ _ => t.ownedPath?.map (· ++ [f])
  | _ => none

/-- Replace each place in `fields` by the variable that stands for it. `byValue` says whether `e` is
    read by value, which moves a place that is not `Copy`. -/
private def replaceFields (fuel : Nat) (isCopy : InferTy -> Bool) (root : String) (fields : List (List String))
    (inLambda byValue : Bool) (e : TExpr) : StateM UpdateScan TExpr := do
  match fuel with
  | 0 => modify ({ · with usesWhole := true }); return e
  | fuel' + 1 =>
    let go := replaceFields fuel' isCopy root fields inLambda
    let goUnder (names : List String) (byValue : Bool) (e : TExpr) : StateM UpdateScan TExpr :=
      if names.contains root then pure e else go byValue e
    let goGuards (names : List String) (gs : List TGuardBranch) : StateM UpdateScan (List TGuardBranch) :=
      gs.mapM fun g => return { cond := <- g.cond.mapM (goUnder names true), body := <- goUnder names true g.body }
    match e with
    | .intLit _ _ | .int32Lit _ _ | .uint32Lit _ _ | .uint64Lit _ _ | .byteLit _ _ | .floatLit _ _ | .float32Lit _ _
    | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _ | .topRef _ _ _ _ | .foreignRef _ _ _ _
    | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ | .derivedDebugRef _ _ _ _ => return e
    | .localVar v _ _ =>
      if v == root then modify ({ · with usesWhole := true })
      return e
    | .fieldAccess t viaBorrow rn ras f i ty sp =>
      let moves := byValue && !isCopy ty
      match e.ownedPath? with
      | some path =>
        if fields.contains path then
          if moves || inLambda then modify ({ · with takesField := true })
          return .localVar (String.intercalate "." path) ty sp
        else return .fieldAccess (<- go moves t) viaBorrow rn ras f i ty sp
      | none => return .fieldAccess (<- go (if viaBorrow then byValue else moves) t) viaBorrow rn ras f i ty sp
    | .ctorVal c tn ias args ty sp => return .ctorVal c tn ias (<- args.mapM (go true)) ty sp
    | .tupleLit es ty sp => return .tupleLit (<- es.mapM (go true)) ty sp
    | .arrayLit es ety ty sp => return .arrayLit (<- es.mapM (go true)) ety ty sp
    | .recordLit rn ias fs ty sp => return .recordLit rn ias (<- fs.mapM fun (n, v) => return (n, <- go true v)) ty sp
    | .recordUpdate b rn ras us ty sp =>
      return .recordUpdate (<- go true b) rn ras (<- us.mapM fun (p, v) => return (p, <- go true v)) ty sp
    | .borrow t ty sp => return .borrow (<- go false t) ty sp
    | .copyExpr t srcIsBorrow ty sp => return .copyExpr (<- go false t) srcIsBorrow ty sp
    | .lambda ps body ty sp =>
      if (ps.flatMap (fun (p, _) => collectTPatNames 64 p)).contains root then return e
      else return .lambda ps (<- replaceFields fuel' isCopy root fields true true body) ty sp
    | .call f args ty sp => return .call (<- go false f) (<- args.mapM (go true)) ty sp
    | .unary op a ty sp => return .unary op (<- go true a) ty sp
    | .binary op l r oty ty sp =>
      let byValue := op != .eq && op != .neq
      return .binary op (<- go byValue l) (<- go byValue r) oty ty sp
    | .letIn bs body ty sp =>
      let mut bound : List String := []
      let mut out : List TLetBind := []
      for b in bs do
        out := out ++ [{ b with rhs := <- goUnder bound true b.rhs }]
        bound := bound ++ collectTPatNames 64 b.pat
      return .letIn out (<- goUnder bound true body) ty sp
    | .caseOf scrut sty viaBorrow arms ty sp =>
      let scrut <- go (!viaBorrow) scrut
      let arms <- arms.mapM fun a => do
        let bound := collectTPatNames 64 a.pat
        return { a with guards := <- goGuards bound a.guards, body := <- a.body.mapM (goUnder bound true) }
      return .caseOf scrut sty viaBorrow arms ty sp
    | .caseGuards gs ty sp => return .caseGuards (<- goGuards [] gs) ty sp

/-- A pattern that takes the record at `path` apart, an expression that puts it back together with
    `updates`, and the paths of the variables bound in between. Each update is the rest of its field path
    and the variable holding the new value. -/
private def takeApart (fuel : Nat) (tenv : TypeEnv) (sp : Span) (path : List String) (recName : String)
    (recArgs : List InferTy) (ty : InferTy) (updates : List (List ResolvedFieldStep × String)) :
    Option (TPat × TExpr × List (List String)) := do
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let info <- tenv.findRecord recName
    let parts <- ((List.range info.fields.length).zip info.fields).mapM fun (i, (f, rawTy)) => do
      let fty := substVars (info.typeParams.zip recArgs) rawTy
      let here := path ++ [f]
      let name := String.intercalate "." here
      let old := (TPat.var name fty sp, TExpr.localVar name fty sp, [here])
      let deeper := updates.filterMap fun (steps, v) =>
        match steps with
        | s :: rest => if s.fieldName == f then some (rest, v) else none
        | [] => none
      let (pat, value, bound) <-
        match deeper with
        | [] => some old
        | [([], v)] => some (old.1, TExpr.localVar v fty sp, old.2.2)
        | (next :: _, _) :: _ =>
          if (vecDim? next.recName).isSome then
            let new := deeper.map fun (steps, v) => (steps, TExpr.localVar v .float32 sp)
            some (old.1, .recordUpdate old.2.1 next.recName [] new fty sp, old.2.2)
          else takeApart fuel' tenv sp here next.recName next.recArgs fty deeper
        | _ => none
      some ((f, i, pat), (f, value), bound)
    some (.record recName recArgs (parts.map (·.1)) [] ty sp, .recordLit recName recArgs (parts.map (·.2.1)) ty sp,
      parts.flatMap (·.2.2))

/-- Rewrite `{ base | updates }` as described above if a new value uses up a field of `base`, and nothing
    after that needs the whole record. New values before that point are computed first, as usual. -/
def splitRecordUpdate? (tenv : TypeEnv) (subst : Subst) (base : TExpr) (recName : String) (recArgs : List InferTy)
    (updates : List (List ResolvedFieldStep × TExpr)) (ty : InferTy) (sp : Span) : Option TExpr := do
  let isCopy (t : InferTy) : Bool := classifyOwnership tenv [] subst t == .copy
  if isCopy ty then none
  let path <- base.ownedPath?
  let root <- path.head?
  let place := String.intercalate "." path
  let newName (steps : List ResolvedFieldStep) : String :=
    String.intercalate "." (place :: steps.map (·.fieldName)) ++ "$new"
  let (pat, rebuilt, fields) <- takeApart 64 tenv sp path recName recArgs ty (updates.map fun (steps, _) => (steps, newName steps))
  let scanned := updates.map fun (steps, v) => (steps, v, (replaceFields 4096 isCopy root fields false true v).run {})
  let bind (steps : List ResolvedFieldStep) (v : TExpr) : TLetBind :=
    let vty := (steps.getLast?.map (·.fieldTy)).getD ty
    { pat := .var (newName steps) vty sp, patTy := vty, rhs := v }
  let whole := scanned.takeWhile (fun (_, _, _, s) => !s.takesField)
  let split := scanned.drop whole.length
  if split.isEmpty || split.any (fun (_, _, _, s) => s.usesWhole) then none
  some (.letIn (whole.map (fun (steps, v, _) => bind steps v) ++ [{ pat := pat, patTy := ty, rhs := base }] ++
    split.map (fun (steps, _, v, _) => bind steps v)) rebuilt ty sp)

end Xylem.Core
