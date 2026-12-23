import Xylem.Core.CoreIr

namespace Xylem.Core

/-!
Deterministic Scope-Exit & Branch-Exit Affine Drop Insertion Pass (`CoreProgram → CoreProgram`).
- Pure and total (zero `partial`), exhaustive over every `CoreExpr` constructor.
- Tracks live heap-owning variables (`prog.needsDrop ty == true`) across ANF bindings and branches.
- Drops live unmoved affine values in reverse lexical order at scope exit and at the exit of
  `caseBool`/`caseInt` branches when a sibling branch moved an outer variable.
- Never drops `.borrow _`, scalars, `.console`, `.file`, or closure `captures` inside a `CoreClosureFn`.
- Preserves tail calls whenever no live owned locals remain to be dropped after the call.
-/

private abbrev LiveSet := List (String × Ty)

private def removeLive (name : String) (live : LiveSet) : LiveSet :=
  live.filter (fun (n, _) => n != name)

private def consumeAtom (prog : CoreProgram) (live : LiveSet) : Atom -> LiveSet
  | .var name ty =>
    if prog.needsDrop ty then removeLive name live else live
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => live

private def consumeAtomUncond (live : LiveSet) : Atom -> LiveSet
  | .var name _ => removeLive name live
  | .intLit _ | .byteLit _ | .floatLit _ | .boolLit _ | .charLit _ | .unitLit => live

private def consumeAtoms (prog : CoreProgram) (live : LiveSet) (args : List Atom) : LiveSet :=
  args.foldl (consumeAtom prog) live

private def wrapDropsAtExit (drops : LiveSet) (expr : CoreExpr) (uid : Nat) : CoreExpr × Nat :=
  if drops.isEmpty then
    (expr, uid)
  else
    let emitDropChain (k : CoreExpr) (startId : Nat) : CoreExpr × Nat :=
      drops.foldl
        (fun (acc, id) (n, t) =>
          (.letVal s!"_drp_{id}" .unit (.dropVal (.var n t) t) acc, id + 1))
        (k, startId)
    match expr with
    | .atom a =>
      -- Drops run in reverse lexical order (drops is newest-first; foldr/reverse runs newest-first!).
      let (wrapped, nextId) :=
        drops.reverse.foldl
          (fun (acc, id) (n, t) =>
            (.letVal s!"_drp_{id}" .unit (.dropVal (.var n t) t) acc, id + 1))
          (.atom a, uid)
      (wrapped, nextId)
    | other =>
      let resTy := other.ty
      let retName := s!"_ret_{uid}"
      let (dropChain, nextId) :=
        drops.reverse.foldl
          (fun (acc, id) (n, t) =>
            (.letVal s!"_drp_{id}" .unit (.dropVal (.var n t) t) acc, id + 1))
          (.atom (.var retName resTy), uid + 1)
      let _ := emitDropChain
      (.letVal retName resTy other dropChain, nextId)

/-- Insert deterministic drops throughout a `CoreExpr`.
    Returns `(rewrittenExpr, remainingLiveVars, diverged, nextUid)`. -/
private def insertDropsExpr (fuel : Nat) (prog : CoreProgram) (liveIn : LiveSet)
    (uid : Nat) (expr : CoreExpr) : CoreExpr × LiveSet × Bool × Nat :=
  match fuel with
  | 0 => (expr, liveIn, false, uid)
  | fuel' + 1 =>
    match expr with
    | .atom a =>
      (expr, consumeAtom prog liveIn a, false, uid)
    | .stringLit _ =>
      (expr, liveIn, false, uid)
    | .unary _ arg _ =>
      (expr, consumeAtom prog liveIn arg, false, uid)
    | .binary _ lhs rhs _ =>
      let l1 := consumeAtom prog liveIn lhs
      let l2 := consumeAtom prog l1 rhs
      (expr, l2, false, uid)
    | .callDirect _ args _ =>
      (expr, consumeAtoms prog liveIn args, false, uid)
    | .callForeign _ args _ =>
      (expr, consumeAtoms prog liveIn args, false, uid)
    | .makeClosure _ captures _ =>
      (expr, consumeAtoms prog liveIn captures, false, uid)
    | .callClosure _callee args _ =>
      -- Calling a closure borrows `callee` (does NOT move it), and moves owned `args`.
      (expr, consumeAtoms prog liveIn args, false, uid)
    | .makeTuple elems _ =>
      (expr, consumeAtoms prog liveIn elems, false, uid)
    | .tupleProj _ _ _ =>
      (expr, liveIn, false, uid)
    | .makeRecord _ fields _ =>
      (expr, consumeAtoms prog liveIn fields, false, uid)
    | .recordProj _ _ _ _ =>
      (expr, liveIn, false, uid)
    | .recordSetInPlace target _ _ val _ =>
      let l1 := consumeAtom prog liveIn target
      let l2 := consumeAtom prog l1 val
      (expr, l2, false, uid)
    | .makeCtor _ _ fields _ =>
      (expr, consumeAtoms prog liveIn fields, false, uid)
    | .ctorTag _ _ =>
      (expr, liveIn, false, uid)
    | .ctorProj _ _ _ _ _ =>
      (expr, liveIn, false, uid)
    | .makeArray elems _ =>
      (expr, consumeAtoms prog liveIn elems, false, uid)
    | .arraySet arr _ val _ =>
      let l1 := consumeAtom prog liveIn arr
      let l2 := consumeAtom prog l1 val
      (expr, l2, false, uid)
    | .arraySwap arr _ _ _ =>
      (expr, consumeAtom prog liveIn arr, false, uid)
    | .borrowVal _ _ =>
      -- Creating a read-only borrow NEVER moves `target`.
      (expr, liveIn, false, uid)
    | .takeOwned target _ =>
      -- Ownership transfer (e.g. pattern match commit on `.var` / `.unboxedWrapper`):
      -- removes `target` if it was in `liveIn`.
      (expr, consumeAtomUncond liveIn target, false, uid)
    | .cloneVal _ _ =>
      -- `cloneVal` operates on a borrowed source; never moves it.
      (expr, liveIn, false, uid)
    | .dropVal target _ =>
      (expr, consumeAtomUncond liveIn target, false, uid)
    | .freeShallow target =>
      (expr, consumeAtomUncond liveIn target, false, uid)
    | .trap _ _ =>
      (expr, liveIn, true, uid)
    | .letVal name ty rhs body =>
      let (rhs', liveAfterRhs, divRhs, uid1) := insertDropsExpr fuel' prog liveIn uid rhs
      if divRhs then
        (rhs', liveIn, true, uid1)
      else
        let liveForBody :=
          if prog.needsDrop ty then (name, ty) :: liveAfterRhs else liveAfterRhs
        let (body', liveAfterBody, divBody, uid2) := insertDropsExpr fuel' prog liveForBody uid1 body
        if divBody then
          (.letVal name ty rhs' body', liveAfterRhs, true, uid2)
        else
          let nameStillLive := liveAfterBody.any (fun (n, _) => n == name)
          let outerLive := removeLive name liveAfterBody
          let (bodyFinal, uid3) :=
            if nameStillLive then wrapDropsAtExit [(name, ty)] body' uid2
            else (body', uid2)
          (.letVal name ty rhs' bodyFinal, outerLive, false, uid3)
    | .caseBool scrut onTrue onFalse resTy =>
      let (t', liveT, divT, uid1) := insertDropsExpr fuel' prog liveIn uid onTrue
      let (f', liveF, divF, uid2) := insertDropsExpr fuel' prog liveIn uid1 onFalse
      if divT && divF then
        (.caseBool scrut t' f' resTy, liveIn, true, uid2)
      else if divT then
        (.caseBool scrut t' f' resTy, liveF, false, uid2)
      else if divF then
        (.caseBool scrut t' f' resTy, liveT, false, uid2)
      else
        let commonLive := liveIn.filter fun (n, _) =>
          liveT.any (·.1 == n) && liveF.any (·.1 == n)
        let extraT := liveT.filter fun (n, _) => !(commonLive.any (·.1 == n))
        let extraF := liveF.filter fun (n, _) => !(commonLive.any (·.1 == n))
        let (tFinal, uid3) := wrapDropsAtExit extraT t' uid2
        let (fFinal, uid4) := wrapDropsAtExit extraF f' uid3
        (.caseBool scrut tFinal fFinal resTy, commonLive, false, uid4)
    | .caseInt scrut branches defaultBranch resTy =>
      Id.run do
        let mut curUid := uid
        let mut processed : List (Int × CoreExpr × LiveSet × Bool) := []
        for (k, br) in branches do
          let (br', lBr, dBr, nextUid) := insertDropsExpr fuel' prog liveIn curUid br
          processed := processed ++ [(k, br', lBr, dBr)]
          curUid := nextUid
        let (def', liveDef, divDef, uidAfterDef) := insertDropsExpr fuel' prog liveIn curUid defaultBranch
        curUid := uidAfterDef
        let nonDivLives : List LiveSet :=
          (processed.filterMap fun (_, _, l, d) => if d then none else some l)
          ++ (if divDef then [] else [liveDef])
        match nonDivLives with
        | [] =>
          let rawBrs := processed.map (fun (k, e, _, _) => (k, e))
          return (.caseInt scrut rawBrs def' resTy, liveIn, true, curUid)
        | firstL :: restLs =>
          let allLives := firstL :: restLs
          let commonLive := liveIn.filter fun (n, _) =>
            allLives.all (fun ls => ls.any (·.1 == n))
          let mut finalBrs : List (Int × CoreExpr) := []
          for (k, br', lBr, dBr) in processed do
            if dBr then
              finalBrs := finalBrs ++ [(k, br')]
            else
              let extra := lBr.filter (fun (n, _) => !(commonLive.any (·.1 == n)))
              let (brFinal, nextUid) := wrapDropsAtExit extra br' curUid
              curUid := nextUid
              finalBrs := finalBrs ++ [(k, brFinal)]
          let mut defFinal := def'
          if !divDef then
            let extra := liveDef.filter (fun (n, _) => !(commonLive.any (·.1 == n)))
            let (df, nextUid) := wrapDropsAtExit extra def' curUid
            curUid := nextUid
            defFinal := df
          return (.caseInt scrut finalBrs defFinal resTy, commonLive, false, curUid)

/-- Run deterministic drop insertion across all user functions and closures of a `CoreProgram`. -/
def insertProgramDrops (prog : CoreProgram) : CoreProgram :=
  let newFns := prog.functions.map fun fn =>
    if fn.isCompilerGenerated then
      fn
    else
      let initLive := fn.params.filter (fun (_, t) => prog.needsDrop t)
      let (body1, remLive, div, uid1) := insertDropsExpr 8192 prog initLive 0 fn.body
      let (bodyFinal, _) :=
        if div then (body1, uid1) else wrapDropsAtExit remLive body1 uid1
      { fn with body := bodyFinal }
  let newClos := prog.closures.map fun clo =>
    -- Closure `captures` are owned by the closure env (dropped by `@xy_drop_clo_*`),
    -- NEVER dropped on individual closure invocations; only `clo.params` are owned per call.
    let initLive := clo.params.filter (fun (_, t) => prog.needsDrop t)
    let (body1, remLive, div, uid1) := insertDropsExpr 8192 prog initLive 0 clo.body
    let (bodyFinal, _) :=
      if div then (body1, uid1) else wrapDropsAtExit remLive body1 uid1
    { clo with body := bodyFinal }
  { prog with functions := newFns, closures := newClos }

end Xylem.Core
