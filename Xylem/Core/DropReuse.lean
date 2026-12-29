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

/-! ### Early / Pre-Tail-Call Drop Hoisting (`hoistEarlyDropsProgram`)

When a local owned variable `d` is only borrowed (never moved) inside a scope that ends in a
tail call (such as a recursive loop), `insertDropsExpr`'s scope-exit `wrapDropsAtExit` emits:
  `let _ret = <body ending in tail call>; let _drp = dropVal d; _ret`
which both retains `d` on the heap until the loop returns AND breaks LLVM tail-call optimization.

`hoistEarlyDropsProgram` pushes each deferred `dropVal d` down into `<body ...>` to the
earliest point where neither `d` nor any variable transitively able to carry a borrow of `d`
is referenced again, eliminating the `_ret` wrapper whenever all drops are placed so tail calls
remain in true tail position with O(1) stack and O(1) heap! -/

/-- Conservative, fail-closed check for whether a value of Core type `t` can hold a borrow/pointer. -/
def tyMayCarryBorrow (prog : CoreProgram) (t : Ty) : Bool :=
  let rec go (fuel : Nat) (visited : List String) (ty : Ty) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .unit | .string
      | .console | .file | .scope
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => false
      | .borrow _ | .slice _ | .strSlice | .fn _ _ => true
      | .array e | .box e | .arena e | .slotMap e | .compactSlotMap e | .gcArena e
      | .sender e | .receiver e | .reply e | .awaiter e => go fuel' visited e
      | .secondaryMap _ v => go fuel' visited v
      | .reqSender q r | .reqReceiver q r =>
        go fuel' visited q || go fuel' visited r
      | .tuple es => es.any (go fuel' visited)
      | .record mn =>
        if visited.contains mn then false
        else
          match prog.records.find? (fun r => r.monoName == mn) with
          | some mrec => mrec.fields.any (fun (_, ft) => go fuel' (mn :: visited) ft)
          | none => true
      | .adt mn =>
        if visited.contains mn then false
        else
          match prog.adts.find? (fun a => a.monoName == mn) with
          | some madt =>
            match madt.repr with
            | .fieldlessEnum => false
            | .unboxedWrapper inner => go fuel' (mn :: visited) inner
            | .unboxedTagged => madt.ctors.any (fun c => c.fields.any (go fuel' (mn :: visited)))
          | none => true
  go 64 [] t

/-- Conservative, fail-closed check for whether a Core type can contain a channel/sync endpoint,
    task scope, or closure (a potential side-effect borrow sink via `Channel.send` / `Oneshot.send` /
    closures capturing channels). -/
def tyMayContainChannelOrFn (prog : CoreProgram) (t : Ty) : Bool :=
  let rec go (fuel : Nat) (visited : List String) (ty : Ty) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .int | .int32 | .uint32 | .uint64 | .byte | .float | .float32
      | .vec2 | .vec3 | .vec4 | .bool | .char | .unit | .string
      | .strSlice | .console | .file
      | .arenaId _ | .slotId _ | .compactSlotId _ | .gcId _ => false
      | .fn _ _ | .scope | .sender _ | .receiver _ | .reply _ | .awaiter _
      | .reqSender _ _ | .reqReceiver _ _ => true
      | .borrow e | .slice e | .array e | .box e | .arena e
      | .slotMap e | .compactSlotMap e | .gcArena e => go fuel' visited e
      | .secondaryMap q r => go fuel' visited q || go fuel' visited r
      | .tuple es => es.any (go fuel' visited)
      | .record mn =>
        if visited.contains mn then false
        else
          match prog.records.find? (fun r => r.monoName == mn) with
          | some mrec => mrec.fields.any (fun (_, ft) => go fuel' (mn :: visited) ft)
          | none => true
      | .adt mn =>
        if visited.contains mn then false
        else
          match prog.adts.find? (fun a => a.monoName == mn) with
          | some madt =>
            match madt.repr with
            | .fieldlessEnum => false
            | .unboxedWrapper inner => go fuel' (mn :: visited) inner
            | .unboxedTagged => madt.ctors.any (fun c => c.fields.any (go fuel' (mn :: visited)))
          | none => true
  go 64 [] t

/-! Conservative check for whether `e` contains any call that could smuggle a borrowed reference
    out via a channel/sync/task side-effect or closure capture without returning it in `e.ty`. -/
mutual
  def branchesHaveBorrowSink (prog : CoreProgram) : List (Int × CoreExpr) -> Bool
    | [] => false
    | (_, b) :: rest => exprHasBorrowSink prog b || branchesHaveBorrowSink prog rest

  def exprHasBorrowSink (prog : CoreProgram) : CoreExpr -> Bool
    | .unary _ a _ => tyMayContainChannelOrFn prog a.ty
    | .binary op l r _ =>
      op == .chanSend || op == .oneshotSend || op == .reqChanCall ||
      tyMayContainChannelOrFn prog l.ty || tyMayContainChannelOrFn prog r.ty
    | .callClosure _ _ _ => true
    | .callDirect _ args _ | .callForeign _ args _ =>
      args.any (fun a => tyMayContainChannelOrFn prog a.ty)
    | .primCall op args _ =>
      op == .taskSpawn || op == .taskScope || op == .taskScopeWith ||
      args.any (fun a => tyMayContainChannelOrFn prog a.ty)
    | .letVal _ _ rhs body => exprHasBorrowSink prog rhs || exprHasBorrowSink prog body
    | .caseBool _ t f _ => exprHasBorrowSink prog t || exprHasBorrowSink prog f
    | .caseInt _ brs defBr _ => branchesHaveBorrowSink prog brs || exprHasBorrowSink prog defBr
    | _ => false
end

/-! Syntactic divergence predicate matching `insertDropsExpr`'s `div` flag:
    `exprDiverges e = true` guarantees `evalExpr` can never produce `.ok v`, so a diverging branch
    never reaches an outer scope-exit drop (and may have moved/dropped outer variables before trapping). -/
mutual
  def branchesDiverge : List (Int × CoreExpr) -> Bool
    | [] => true
    | (_, b) :: rest => exprDiverges b && branchesDiverge rest

  def exprDiverges : CoreExpr -> Bool
    | .trap _ _ => true
    | .letVal _ _ _ body => exprDiverges body
    | .caseBool _ t f _ => exprDiverges t && exprDiverges f
    | .caseInt _ brs defBr _ => branchesDiverge brs && exprDiverges defBr
    | _ => false
end

def atomUsesAny (vars : List String) : Atom -> Bool
  | .var n _ => vars.contains n
  | _ => false

mutual
  def branchesUseAny (vars : List String) : List (Int × CoreExpr) -> Bool
    | [] => false
    | (_, b) :: rest => exprUsesAny vars b || branchesUseAny vars rest

  def exprUsesAny (vars : List String) : CoreExpr -> Bool
    | .atom a => atomUsesAny vars a
    | .stringLit _ => false
    | .unary _ a _ => atomUsesAny vars a
    | .binary _ l r _ => atomUsesAny vars l || atomUsesAny vars r
    | .callDirect _ args _ | .callForeign _ args _ | .primCall _ args _
    | .makeClosure _ args _ | .makeTuple args _ | .makeRecord _ args _
    | .makeCtor _ _ args _ | .makeArray args _ => args.any (atomUsesAny vars)
    | .callClosure c args _ => atomUsesAny vars c || args.any (atomUsesAny vars)
    | .tupleProj t _ _ | .recordProj t _ _ _ | .ctorTag t _ | .ctorProj t _ _ _ _
    | .borrowVal t _ | .takeOwned t _ | .cloneVal t _ | .dropVal t _ | .freeShallow t =>
      atomUsesAny vars t
    | .recordSetInPlace t _ _ v _ => atomUsesAny vars t || atomUsesAny vars v
    | .arraySet a i v _ => atomUsesAny vars a || atomUsesAny vars i || atomUsesAny vars v
    | .arraySwap a i j _ => atomUsesAny vars a || atomUsesAny vars i || atomUsesAny vars j
    | .trap _ _ => false
    | .letVal v _ rhs body =>
      exprUsesAny vars rhs || exprUsesAny (vars.filter (· != v)) body
    | .caseBool s t f _ =>
      atomUsesAny vars s || exprUsesAny vars t || exprUsesAny vars f
    | .caseInt s brs d _ =>
      atomUsesAny vars s || branchesUseAny vars brs || exprUsesAny vars d
end

def isDrpPrefix (s : String) : Bool :=
  match s.toList with
  | '_' :: 'd' :: 'r' :: 'p' :: '_' :: _ => true
  | _ => false

def endsWithDrpRet (s : String) : Bool :=
  match s.toList.reverse with
  | 'r' :: '_' :: _ => true
  | _ => false

def isDrpRetName (s : String) : Bool :=
  isDrpPrefix s && endsWithDrpRet s

/-- Top-down lexical alias map: maps each in-scope borrow-carrying binder `v` to the root variables
    it may transitively borrow from (used so inner `wrapDropsAtExit` hoisting never frees an outer
    variable while an outer-bound borrow alias is still live). -/
abbrev AliasEnv := List (String × List String)

def varOrigins (env : AliasEnv) (x : String) : List String :=
  x :: ((env.find? (fun p => p.1 == x)).map Prod.snd).getD []

def atomAllVars : Atom -> List String
  | .var n _ => [n]
  | _ => []

mutual
  def branchesAllVars : List (Int × CoreExpr) -> List String
    | [] => []
    | (_, b) :: rest => exprAllVars b ++ branchesAllVars rest

  def exprAllVars : CoreExpr -> List String
    | .atom a => atomAllVars a
    | .stringLit _ => []
    | .unary _ a _ => atomAllVars a
    | .binary _ l r _ => atomAllVars l ++ atomAllVars r
    | .callDirect _ args _ | .callForeign _ args _ | .primCall _ args _
    | .makeClosure _ args _ | .makeTuple args _ | .makeRecord _ args _
    | .makeCtor _ _ args _ | .makeArray args _ => args.flatMap atomAllVars
    | .callClosure c args _ => atomAllVars c ++ args.flatMap atomAllVars
    | .tupleProj t _ _ | .recordProj t _ _ _ | .ctorTag t _ | .ctorProj t _ _ _ _
    | .borrowVal t _ | .takeOwned t _ | .cloneVal t _ | .dropVal t _ | .freeShallow t =>
      atomAllVars t
    | .recordSetInPlace t _ _ v _ => atomAllVars t ++ atomAllVars v
    | .arraySet a i v _ => atomAllVars a ++ atomAllVars i ++ atomAllVars v
    | .arraySwap a i j _ => atomAllVars a ++ atomAllVars i ++ atomAllVars j
    | .trap _ _ => []
    | .letVal _ _ rhs body => exprAllVars rhs ++ exprAllVars body
    | .caseBool s t f _ => atomAllVars s ++ exprAllVars t ++ exprAllVars f
    | .caseInt s brs d _ => atomAllVars s ++ branchesAllVars brs ++ exprAllVars d
end

def exprOrigins (env : AliasEnv) (e : CoreExpr) : List String :=
  (exprAllVars e).flatMap (varOrigins env)

mutual
  def branchesBindAny (vars : List String) : List (Int × CoreExpr) -> Bool
    | [] => false
    | (_, b) :: rest => exprBindsAny vars b || branchesBindAny vars rest

  def exprBindsAny (vars : List String) : CoreExpr -> Bool
    | .letVal v _ rhs body =>
      vars.contains v || exprBindsAny vars rhs || exprBindsAny vars body
    | .caseBool _ t f _ => exprBindsAny vars t || exprBindsAny vars f
    | .caseInt _ brs d _ => branchesBindAny vars brs || exprBindsAny vars d
    | _ => false
end

def initialTainted (env : AliasEnv) (d : String) : List String :=
  d :: (env.filter (fun p => p.2.contains d)).map Prod.fst

/-- Recognize a `wrapDropsAtExit`-shaped drop tail for owned heap variables:
    `let drp_1 = dropVal d_1; ...; let drp_k = dropVal d_k; (retName : retTy)`. -/
def extractDropTail (retName : String) (retTy : Ty) : CoreExpr -> Option (List (String × String × Ty))
  | .atom (.var v vty) => if v == retName && vty == retTy then some [] else none
  | .letVal drpName .unit (.dropVal (.var d dty) dty') rest =>
    if dty == dty' && !dty.isBorrow && d != retName && drpName != retName &&
       isDrpPrefix drpName && !endsWithDrpRet drpName then
      match extractDropTail retName retTy rest with
      | some more => some ((drpName, d, dty) :: more)
      | none => none
    else none
  | _ => none

/-! True iff at least one non-diverging path in `e` reaches a point where `tainted` is completely
    dead before a non-atom expression (so hoisting `dropVal` genuinely frees earlier / enables TCO). -/
mutual
  def branchesCanDropEarly (prog : CoreProgram) (d : String) (tainted : List String) :
      List (Int × CoreExpr) -> Bool
    | [] => false
    | (_, b) :: rest => canDropEarly prog d tainted b || branchesCanDropEarly prog d tainted rest

  def canDropEarly (prog : CoreProgram) (d : String) (tainted : List String) (e : CoreExpr) : Bool :=
    if exprDiverges e then
      false
    else
      match e with
      | .letVal v .unit (.dropVal target _) body =>
        if tainted.contains v then false
        else if atomUsesAny tainted target then
          if target.ty.isBorrow || atomUsesAny [d] target then false
          else canDropEarly prog d tainted body
        else
          canDropEarly prog d tainted body
      | .letVal v vty rhs body =>
        if !exprUsesAny tainted rhs && !exprUsesAny tainted body && !exprBindsAny tainted (.letVal v vty rhs body) then
          true
        else if tainted.contains v then
          false
        else if exprUsesAny tainted rhs && exprHasBorrowSink prog rhs then
          false
        else
          let tainted' :=
            if (exprUsesAny tainted rhs || exprBindsAny tainted rhs) && tyMayCarryBorrow prog vty then v :: tainted
            else tainted
          canDropEarly prog d tainted' body
      | .caseBool s t f _ =>
        if atomUsesAny tainted s then false
        else canDropEarly prog d tainted t || canDropEarly prog d tainted f
      | .caseInt s brs defBr _ =>
        if atomUsesAny tainted s then false
        else branchesCanDropEarly prog d tainted brs || canDropEarly prog d tainted defBr
      | .atom _ => false
      | other => !exprUsesAny tainted other
end

/-! Push a single owned drop `(drpName, d, dty)` down into `e` to the earliest dead point on every
    non-diverging path.
    - On diverging (`exprDiverges`) sub-expressions, returns `some e` unchanged (matching
      `wrapDropsAtExit`, where outer drops are never reached on a trapping path, preventing
      double-free when a diverging branch already moved/dropped `d`).
    - Refuses to push past any `letVal` whose RHS uses `tainted` and contains a borrow sink
      (`Channel.send`, `Oneshot.send`, `Task.spawn`, closure call, etc.).
    - Never hoists `dropVal d` before an expression that mentions or shadows any variable in
      `tainted` (which starts from `d` plus ALL outer-bound borrow aliases of `d` in `AliasEnv`!).
    - When `tainted` is dead in `e`, inserts `dropVal d` immediately BEFORE `e` (stepping past
      existing leading owned non-`d` `dropVal` bindings to preserve reverse lexical order).
    - When a `caseBool`/`caseInt` branch still uses `tainted` at its leaf while a sibling branch
      drops early, wraps only that branch's leaf with `retName = s!"{drpName}_r"` (zero UAF!). -/
mutual
  def pushDropBranches (prog : CoreProgram) (drpName d : String) (dty : Ty) (tainted : List String) :
      List (Int × CoreExpr) -> Option (List (Int × CoreExpr))
    | [] => some []
    | (k, b) :: rest => do
      let b' <- pushSingleDrop prog drpName d dty tainted b
      let rest' <- pushDropBranches prog drpName d dty tainted rest
      some ((k, b') :: rest')

  def pushSingleDrop (prog : CoreProgram) (drpName d : String) (dty : Ty)
      (tainted : List String) (e : CoreExpr) : Option CoreExpr :=
    if exprDiverges e then
      some e
    else
      let wrapLeaf (leaf : CoreExpr) : CoreExpr :=
        let leafRet := s!"{drpName}_r"
        let resTy := leaf.ty
        .letVal leafRet resTy leaf
          (.letVal drpName .unit (.dropVal (.var d dty) dty) (.atom (.var leafRet resTy)))
      match e with
      | .letVal v .unit (.dropVal target targetTy) body =>
        -- Preserve reverse lexical order by stepping past already-placed owned drops that don't
        -- shadow `tainted`/`drpName` and don't drop `d` or a `.borrow` slot of `d`.
        if tainted.contains v || v == drpName then none
        else if atomUsesAny tainted target && (target.ty.isBorrow || atomUsesAny [d] target) then none
        else
          match pushSingleDrop prog drpName d dty tainted body with
          | some body' => some (.letVal v .unit (.dropVal target targetTy) body')
          | none => none
      | .letVal v vty rhs body =>
        if !exprUsesAny tainted rhs && !exprUsesAny tainted body && !exprBindsAny tainted (.letVal v vty rhs body) then
          some (.letVal drpName .unit (.dropVal (.var d dty) dty) (.letVal v vty rhs body))
        else if tainted.contains v || v == drpName then
          none
        else if exprUsesAny tainted rhs && exprHasBorrowSink prog rhs then
          none
        else
          let tainted' :=
            if (exprUsesAny tainted rhs || exprBindsAny tainted rhs) && tyMayCarryBorrow prog vty then v :: tainted
            else tainted
          match pushSingleDrop prog drpName d dty tainted' body with
          | some body' => some (.letVal v vty rhs body')
          | none => none
      | .caseBool s t f resTy =>
        if atomUsesAny tainted s then
          some (wrapLeaf e)
        else if !exprUsesAny tainted t && !exprUsesAny tainted f && !exprBindsAny tainted e then
          some (.letVal drpName .unit (.dropVal (.var d dty) dty) e)
        else do
          let t' <- pushSingleDrop prog drpName d dty tainted t
          let f' <- pushSingleDrop prog drpName d dty tainted f
          some (.caseBool s t' f' resTy)
      | .caseInt s brs defBr resTy =>
        if atomUsesAny tainted s then
          some (wrapLeaf e)
        else if !branchesUseAny tainted brs && !exprUsesAny tainted defBr && !exprBindsAny tainted e then
          some (.letVal drpName .unit (.dropVal (.var d dty) dty) e)
        else do
          let brs' <- pushDropBranches prog drpName d dty tainted brs
          let defBr' <- pushSingleDrop prog drpName d dty tainted defBr
          some (.caseInt s brs' defBr' resTy)
      | .atom a =>
        if atomUsesAny tainted a then some (wrapLeaf e)
        else some (.letVal drpName .unit (.dropVal (.var d dty) dty) e)
      | other =>
        if exprUsesAny tainted other then some (wrapLeaf other)
        else some (.letVal drpName .unit (.dropVal (.var d dty) dty) other)
end

/-- Try hoisting every drop in `drops` into `rhs` respecting outer aliases `env` and escaped owners
    `noHoist`; returns `(newRhs, unhoistedDrops)`. When an earlier borrow-carrying drop stays
    unhoisted at exit, its origin owners are added to `noHoist` so they are never freed before it. -/
def hoistDropList (prog : CoreProgram) (env : AliasEnv) (noHoist : List String) (rhs : CoreExpr) :
    List (String × String × Ty) -> CoreExpr × List (String × String × Ty)
  | [] => (rhs, [])
  | (drpName, d, dty) :: rest =>
    let leafRet := s!"{drpName}_r"
    let initTainted := initialTainted env d
    let canHoist :=
      !noHoist.contains d &&
      !dty.isBorrow &&
      d != drpName && d != leafRet &&
      !initTainted.contains drpName && !initTainted.contains leafRet &&
      !exprUsesAny [drpName, leafRet] rhs &&
      !exprBindsAny [d, drpName, leafRet] rhs &&
      canDropEarly prog d initTainted rhs
    match if canHoist then pushSingleDrop prog drpName d dty initTainted rhs else none with
    | some rhs' => hoistDropList prog env noHoist rhs' rest
    | none =>
      let noHoist' :=
        if tyMayCarryBorrow prog dty then varOrigins env d ++ noHoist else noHoist
      let (rhsFinal, rem) := hoistDropList prog env noHoist' rhs rest
      (rhsFinal, (drpName, d, dty) :: rem)

def rebuildDropTail (retName : String) (retTy : Ty) : List (String × String × Ty) -> CoreExpr
  | [] => .atom (.var retName retTy)
  | (drpName, d, dty) :: rest =>
    .letVal drpName .unit (.dropVal (.var d dty) dty) (rebuildDropTail retName retTy rest)

/-! Top-down alias-aware + bottom-up early / pre-tail-call drop hoisting pass over a `CoreExpr`. -/
mutual
  def hoistEarlyDropsBranchesWith (prog : CoreProgram) (env : AliasEnv) (noHoist : List String) :
      List (Int × CoreExpr) -> List (Int × CoreExpr)
    | [] => []
    | (k, b) :: rest =>
      (k, hoistEarlyDropsExprWith prog env noHoist b) :: hoistEarlyDropsBranchesWith prog env noHoist rest

  def hoistEarlyDropsExprWith (prog : CoreProgram) (env : AliasEnv) (noHoist : List String) :
      CoreExpr -> CoreExpr
    | .letVal name ty rhs body =>
      let rhs' := hoistEarlyDropsExprWith prog env noHoist rhs
      let noHoistBody :=
        if exprHasBorrowSink prog rhs' then exprOrigins env rhs' ++ noHoist else noHoist
      let envBody :=
        if tyMayCarryBorrow prog ty then
          (name, exprOrigins env rhs') :: env.filter (fun p => p.1 != name)
        else
          env
      let body' := hoistEarlyDropsExprWith prog envBody noHoistBody body
      match extractDropTail name ty body' with
      | some drops =>
        if drops.isEmpty || rhs'.ty != ty || (tyMayCarryBorrow prog ty && (exprOrigins env rhs').contains name) then
          .letVal name ty rhs' body'
        else
          let (rhsHoisted, remDrops) := hoistDropList prog env noHoist rhs' drops
          if remDrops.isEmpty then
            rhsHoisted
          else
            .letVal name ty rhsHoisted (rebuildDropTail name ty remDrops)
      | none =>
        .letVal name ty rhs' body'
    | .caseBool s t f resTy =>
      .caseBool s (hoistEarlyDropsExprWith prog env noHoist t)
        (hoistEarlyDropsExprWith prog env noHoist f) resTy
    | .caseInt s brs defBr resTy =>
      .caseInt s (hoistEarlyDropsBranchesWith prog env noHoist brs)
        (hoistEarlyDropsExprWith prog env noHoist defBr) resTy
    | other => other
end

def hoistEarlyDropsExpr (prog : CoreProgram) (e : CoreExpr) : CoreExpr :=
  hoistEarlyDropsExprWith prog [] [] e

def hoistEarlyDropsFn (prog : CoreProgram) (fn : CoreFn) : CoreFn :=
  if fn.isCompilerGenerated then fn
  else { fn with body := hoistEarlyDropsExpr prog fn.body }

def hoistEarlyDropsClo (prog : CoreProgram) (clo : CoreClosureFn) : CoreClosureFn :=
  { clo with body := hoistEarlyDropsExpr prog clo.body }

/-- Run early / pre-tail-call drop hoisting across all user functions and closures. -/
def hoistEarlyDropsProgram (prog : CoreProgram) : CoreProgram :=
  { prog with
    functions := prog.functions.map (hoistEarlyDropsFn prog)
    closures := prog.closures.map (hoistEarlyDropsClo prog)
  }

end Xylem.Core
