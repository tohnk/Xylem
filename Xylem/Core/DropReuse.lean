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

abbrev LiveSet := List (String × Ty)

def removeLive (name : String) (live : LiveSet) : LiveSet :=
  live.filter (fun (n, _) => n != name)

def consumeAtom (prog : CoreProgram) (live : LiveSet) : Atom -> LiveSet
  | .var name ty =>
    if prog.needsDrop ty then removeLive name live else live
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _
  | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => live

def consumeAtomUncond (live : LiveSet) : Atom -> LiveSet
  | .var name _ => removeLive name live
  | .intLit _ | .int32Lit _ | .uint32Lit _ | .uint64Lit _ | .byteLit _
  | .floatLit _ | .float32Lit _ | .boolLit _ | .charLit _ | .unitLit => live

def consumeAtoms (prog : CoreProgram) (live : LiveSet) (args : List Atom) : LiveSet :=
  args.foldl (consumeAtom prog) live

def emitDropChain (drops : LiveSet) (k : CoreExpr) (startId : Nat) : CoreExpr × Nat :=
  drops.foldl
    (fun (acc, id) (n, t) =>
      (.letVal s!"_drp_{id}" .unit (.dropVal (.var n t) t) acc, id + 1))
    (k, startId)

def wrapDropsAtExit (drops : LiveSet) (expr : CoreExpr) (uid : Nat) : CoreExpr × Nat :=
  if drops.isEmpty then
    (expr, uid)
  else
    match expr with
    | .atom a =>
      -- Drops run in reverse lexical order (`drops` is newest-first; `drops.reverse` folds newest outermost).
      emitDropChain drops.reverse (.atom a) uid
    | other =>
      let resTy := other.ty
      let retName := s!"_ret_{uid}"
      let (dropChain, nextId) := emitDropChain drops.reverse (.atom (.var retName resTy)) (uid + 1)
      (.letVal retName resTy other dropChain, nextId)

def wrapCaseIntBranches (commonLive : LiveSet) (uid : Nat) :
    List (Int × CoreExpr × LiveSet × Bool) -> List (Int × CoreExpr) × Nat
  | [] => ([], uid)
  | (k, br', lBr, dBr) :: rest =>
    if dBr then
      let (restFinal, finUid) := wrapCaseIntBranches commonLive uid rest
      ((k, br') :: restFinal, finUid)
    else
      let extra := lBr.filter (fun (n, _) => !(commonLive.any (·.1 == n)))
      let (brFinal, uid1) := wrapDropsAtExit extra br' uid
      let (restFinal, finUid) := wrapCaseIntBranches commonLive uid1 rest
      ((k, brFinal) :: restFinal, finUid)

/-! Insert deterministic drops throughout a `CoreExpr`.
    Returns `(rewrittenExpr, remainingLiveVars, diverged, nextUid)`. -/
mutual
  def insertDropsBranches (fuel' : Nat) (prog : CoreProgram) (liveIn : LiveSet) (uid : Nat) :
      List (Int × CoreExpr) -> List (Int × CoreExpr × LiveSet × Bool) × Nat
    | [] => ([], uid)
    | (k, br) :: rest =>
      let (br', lBr, dBr, uid1) := insertDropsExpr fuel' prog liveIn uid br
      let (restProc, finUid) := insertDropsBranches fuel' prog liveIn uid1 rest
      ((k, br', lBr, dBr) :: restProc, finUid)

  def insertDropsExpr (fuel : Nat) (prog : CoreProgram) (liveIn : LiveSet)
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
      | .primCall _ args _ =>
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
        let (processed, uid1) := insertDropsBranches fuel' prog liveIn uid branches
        let (def', liveDef, divDef, uid2) := insertDropsExpr fuel' prog liveIn uid1 defaultBranch
        let nonDivLives : List LiveSet :=
          (processed.filterMap fun (_, _, l, d) => if d then none else some l)
          ++ (if divDef then [] else [liveDef])
        match nonDivLives with
        | [] =>
          let rawBrs := processed.map (fun (k, e, _, _) => (k, e))
          (.caseInt scrut rawBrs def' resTy, liveIn, true, uid2)
        | firstL :: restLs =>
          let allLives := firstL :: restLs
          let commonLive := liveIn.filter fun (n, _) =>
            allLives.all (fun ls => ls.any (·.1 == n))
          let (finalBrs, uid3) := wrapCaseIntBranches commonLive uid2 processed
          let (defFinal, uid4) :=
            if divDef then (def', uid3)
            else
              let extra := liveDef.filter (fun (n, _) => !(commonLive.any (·.1 == n)))
              wrapDropsAtExit extra def' uid3
          (.caseInt scrut finalBrs defFinal resTy, commonLive, false, uid4)
end

/-- Transform a single user function with deterministic scope-exit drop insertion. -/
def insertFnDrops (prog : CoreProgram) (fn : CoreFn) : CoreFn :=
  if fn.isCompilerGenerated then
    fn
  else
    -- `liveIn` is newest-first so `wrapDropsAtExit` drops unmoved params in reverse lexical order (`C2-S1-5`).
    let initLive := (fn.params.filter (fun (_, t) => prog.needsDrop t)).reverse
    let (body1, remLive, div, uid1) := insertDropsExpr 8192 prog initLive 0 fn.body
    let (bodyFinal, _) :=
      if div then (body1, uid1) else wrapDropsAtExit remLive body1 uid1
    { fn with body := bodyFinal }

/-- Transform a single lifted closure body function with deterministic scope-exit drop insertion. -/
def insertCloDrops (prog : CoreProgram) (clo : CoreClosureFn) : CoreClosureFn :=
  -- Closure `captures` are owned by the closure env (dropped by `@xy_drop_clo_*`),
  -- NEVER dropped on individual closure invocations; only `clo.params` are owned per call.
  let initLive := (clo.params.filter (fun (_, t) => prog.needsDrop t)).reverse
  let (body1, remLive, div, uid1) := insertDropsExpr 8192 prog initLive 0 clo.body
  let (bodyFinal, _) :=
    if div then (body1, uid1) else wrapDropsAtExit remLive body1 uid1
  { clo with body := bodyFinal }

/-! Exact structural depth of a `CoreExpr` (used to enforce fail-closed fuel coverage for `insertDropsExpr`). -/
mutual
  def coreBranchesDepth : List (Int × CoreExpr) -> Nat
    | [] => 0
    | (_, br) :: rest => max (coreExprDepth br) (coreBranchesDepth rest)

  def coreExprDepth : CoreExpr -> Nat
    | .letVal _ _ rhs body => 1 + max (coreExprDepth rhs) (coreExprDepth body)
    | .caseBool _ onT onF _ => 1 + max (coreExprDepth onT) (coreExprDepth onF)
    | .caseInt _ brs defBr _ => 1 + max (coreBranchesDepth brs) (coreExprDepth defBr)
    | _ => 1
end

/-- Run deterministic drop insertion across all user functions and closures of a `CoreProgram`. -/
def insertProgramDrops (prog : CoreProgram) : CoreProgram :=
  { prog with
    functions := prog.functions.map (insertFnDrops prog)
    closures := prog.closures.map (insertCloDrops prog)
  }

/-- Fail-closed drop insertion pass: verifies every user function and closure body has
    `coreExprDepth ≤ 8192` before running `insertProgramDrops` so `insertDropsExpr` can
    NEVER exhaust fuel and silently skip drop insertion! -/
def insertProgramDropsChecked (prog : CoreProgram) : Except String CoreProgram :=
  match prog.functions.find? (fun fn => !fn.isCompilerGenerated && decide (coreExprDepth fn.body > 8192)) with
  | some fn =>
    .error s!"drop insertion recursion depth limit (8192) exceeded in function `{fn.name}`"
  | none =>
    match prog.closures.find? (fun clo => decide (coreExprDepth clo.body > 8192)) with
    | some clo =>
      .error s!"drop insertion recursion depth limit (8192) exceeded in closure `{clo.name}`"
    | none =>
      .ok (insertProgramDrops prog)

end Xylem.Core
