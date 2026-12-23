import Xylem.Core.TypeCheck

namespace Xylem.Core

/-!
Static Affine Ownership, First-Class Read-Only Lifetime (`&'a T`), & Linear Resource Checker
(SPEC.md Section 4). Pure and total (zero `partial`).

Enforces:
  1. Move-once semantics on affine & linear values (use-after-move error).
  2. Exact-once discharge of every `linear` value on all control-flow paths
     (no implicit drops, no `_` ignore, branch-agreement across `case` arms & guards).
  3. Closures may accept `linear` parameters but may NEVER capture `linear` values;
     captured affine values are moved into the closure environment and accessed read-only
     inside the closure body so closures remain safely callable any number of times.
  4. Multiple read-only borrows `&'a T` are conflict-free; an owner cannot be moved
     while any borrow referencing it is still live (NLL last-use release).
  5. No dangling borrows: borrows to local variables or owned params cannot escape
     their `let` scope or function return, and returned param borrows must match
     the declared return lifetime `'a`.
  6. `copy expr`, `==`/`!=`, calling a closure, and reading `Copy` fields borrow places
     without moving them (`copy` forbids `linear`).
-/

structure OwnershipError where
  file : String
  span : Span
  message : String
  deriving Repr, BEq

inductive BorrowOrigin where
  | localOwner (varName : String) (scopeId : Nat) (varSpan : Span)
  | paramLifetime (ltName : String)
  deriving Repr, BEq

inductive VarStatus where
  | live
  | moved (atSpan : Span)
  deriving Repr, BEq

structure VarSlot where
  name : String
  kind : OwnershipKind
  status : VarStatus
  scopeId : Nat
  origins : List BorrowOrigin -- non-empty when this variable is or stores a borrow
  span : Span
  isCapturedReadOnly : Bool := false
  deriving Repr

abbrev OwnEnv := List VarSlot

def lookupSlot (name : String) : OwnEnv -> Option VarSlot
  | [] => none
  | s :: rest => if s.name == name then some s else lookupSlot name rest

def lookupExactSlot (target : VarSlot) : OwnEnv -> Option VarSlot
  | [] => none
  | s :: rest =>
    if s.name == target.name && s.scopeId == target.scopeId && s.span == target.span then some s
    else lookupExactSlot target rest

def markMoved (name : String) (sp : Span) : OwnEnv -> OwnEnv
  | [] => []
  | s :: rest =>
    if s.name == name then { s with status := .moved sp } :: rest
    else s :: markMoved name sp rest

private def unionOrigins (a b : List BorrowOrigin) : List BorrowOrigin :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

private def extractBorrowLifetimes (s : Subst) (t : InferTy) : List String :=
  let rec go (fuel : Nat) (ty : InferTy) : List String :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match applySubst s ty with
      | .borrow lt inner => lt :: go fuel' inner
      | .con _ lts args => lts ++ args.foldl (fun a e => a ++ go fuel' e) []
      | .tuple es => es.foldl (fun a e => a ++ go fuel' e) []
      | .array e | .arena e => go fuel' e
      | .fn ps r => ps.foldl (fun a e => a ++ go fuel' e) [] ++ go fuel' r
      | _ => []
  go 48 t

private def collectPatNames (fuel : Nat) (p : TPat) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match p with
    | .wild _ _ | .boolLit _ _ | .intLit _ _ | .charLit _ _ | .unitLit _ => []
    | .var n _ _ => [n]
    | .tuple es _ _ => es.foldl (fun a sub => a ++ collectPatNames fuel' sub) []
    | .ctor _ _ _ args _ _ => args.foldl (fun a sub => a ++ collectPatNames fuel' sub) []
    | .record _ _ fs _ _ _ => fs.foldl (fun a (_, _, sub) => a ++ collectPatNames fuel' sub) []

/-- Extract the inferred `InferTy` of a `TExpr` (used to map callee parameter lifetimes to return lifetimes). -/
private def texprTy : TExpr -> InferTy
  | .intLit _ _ => .int
  | .floatLit _ _ => .float
  | .boolLit _ _ => .bool
  | .charLit _ _ => .char
  | .stringLit _ _ => .string
  | .unitLit _ => .unit
  | .localVar _ ty _ => ty
  | .topRef _ _ ty _ => ty
  | .foreignRef _ _ ty _ => ty
  | .builtinRef _ _ ty _ => ty
  | .derivedCompareRef _ _ ty _ => ty
  | .ctorVal _ _ _ _ ty _ => ty
  | .tupleLit _ ty _ => ty
  | .arrayLit _ _ ty _ => ty
  | .recordLit _ _ _ ty _ => ty
  | .fieldAccess _ _ _ _ _ _ ty _ => ty
  | .recordUpdate _ _ _ _ ty _ => ty
  | .borrow _ ty _ => ty
  | .copyExpr _ _ ty _ => ty
  | .lambda _ _ ty _ => ty
  | .call _ _ retTy _ => retTy
  | .unary _ _ ty _ => ty
  | .binary _ _ _ _ resTy _ => resTy
  | .letIn _ _ ty _ => ty
  | .caseOf _ _ _ _ ty _ => ty
  | .caseGuards _ ty _ => ty

/-- Collect all local variable names referenced in a `TExpr` (for NLL borrow liveness and closure capture). -/
private def collectUsedVars (fuel : Nat) (bound : List String) (e : TExpr) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let addIfFree (n : String) : List String := if bound.contains n then [] else [n]
    match e with
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ => []
    | .localVar n _ _ => addIfFree n
    | .ctorVal _ _ _ args _ _ => args.foldl (fun a x => a ++ collectUsedVars fuel' bound x) []
    | .tupleLit es _ _ | .arrayLit es _ _ _ => es.foldl (fun a x => a ++ collectUsedVars fuel' bound x) []
    | .recordLit _ _ fs _ _ => fs.foldl (fun a (_, x) => a ++ collectUsedVars fuel' bound x) []
    | .fieldAccess t _ _ _ _ _ _ _ | .borrow t _ _ | .copyExpr t _ _ _ | .unary _ t _ _ =>
      collectUsedVars fuel' bound t
    | .recordUpdate b _ _ us _ _ =>
      collectUsedVars fuel' bound b ++ us.foldl (fun a (_, v) => a ++ collectUsedVars fuel' bound v) []
    | .lambda ps body _ _ =>
      let pNames := ps.foldl (fun a (p, _) => a ++ collectPatNames 64 p) []
      collectUsedVars fuel' (pNames ++ bound) body
    | .call callee args _ _ =>
      collectUsedVars fuel' bound callee ++ args.foldl (fun a x => a ++ collectUsedVars fuel' bound x) []
    | .binary _ l r _ _ _ => collectUsedVars fuel' bound l ++ collectUsedVars fuel' bound r
    | .letIn binds body _ _ =>
      let rec walkBinds (curBound : List String) (acc : List String) : List TLetBind -> List String
        | [] => acc ++ collectUsedVars fuel' curBound body
        | b :: rest =>
          let u := collectUsedVars fuel' curBound b.rhs
          walkBinds (collectPatNames 64 b.pat ++ curBound) (acc ++ u) rest
      walkBinds bound [] binds
    | .caseGuards gs _ _ =>
      gs.foldl (fun a g =>
        let cu := match g.cond with | some c => collectUsedVars fuel' bound c | none => []
        a ++ cu ++ collectUsedVars fuel' bound g.body) []
    | .caseOf scrut _ _ arms _ _ =>
      let su := collectUsedVars fuel' bound scrut
      arms.foldl (fun a arm =>
        let pNames := collectPatNames 64 arm.pat
        let b2 := pNames ++ bound
        let au :=
          match arm.body with
          | some b => collectUsedVars fuel' b2 b
          | none =>
            arm.guards.foldl (fun ga g =>
              let cu := match g.cond with | some c => collectUsedVars fuel' b2 c | none => []
              ga ++ cu ++ collectUsedVars fuel' b2 g.body) []
        a ++ au) su

def checkEnvNotBorrowing (file : String) (sp : Span) (slotName : String)
    (targetOrigin : BorrowOrigin) (liveAfter : List String) : OwnEnv -> Except OwnershipError Unit
  | [] => .ok ()
  | s :: rest =>
    if s.status == .live && s.origins.contains targetOrigin && liveAfter.contains s.name then
      .error { file := file, span := sp, message := s!"cannot move `{slotName}` while borrow `{s.name}` is still live" }
    else
      checkEnvNotBorrowing file sp slotName targetOrigin liveAfter rest

/-- Check whether moving `slot` is blocked by any active borrow in `env` that is still
    referenced in `liveAfter` (NLL) or in `inExprBorrows` (same-expression borrow conflict). -/
def checkNotBorrowed (file : String) (sp : Span) (slot : VarSlot)
    (env : OwnEnv) (liveAfter : List String) (inExprBorrows : List BorrowOrigin) :
    Except OwnershipError Unit :=
  let targetOrigin := BorrowOrigin.localOwner slot.name slot.scopeId slot.span
  if inExprBorrows.contains targetOrigin then
    .error { file := file, span := sp, message := s!"cannot move `{slot.name}` while it is borrowed in the same expression" }
  else
    checkEnvNotBorrowing file sp slot.name targetOrigin liveAfter env

/-- Bind all pattern variables of `pat` into `env` at `scopeId`, rejecting `_` on linear values. -/
private def bindTPatSlots (file : String) (tenv : TypeEnv) (linVars : List Nat) (s : Subst)
    (scopeId : Nat) (inheritedOrigins : List BorrowOrigin) (pat : TPat) :
    Except OwnershipError (List VarSlot) := do
  let rec go (fuel : Nat) (p : TPat) : Except OwnershipError (List VarSlot) := do
    match fuel with
    | 0 => return []
    | fuel' + 1 =>
      match p with
      | .wild pty sp =>
        if classifyOwnership tenv linVars s pty == .linear then
          throw { file := file, span := sp, message := "cannot ignore a `linear` value with `_`; it must be bound and explicitly discharged" }
        return []
      | .var name pty sp =>
        let k := classifyOwnership tenv linVars s pty
        if k == .linear && name.startsWith "_" then
          throw { file := file, span := sp, message := s!"cannot ignore linear binding `{name}` with leading `_`; linear values must be explicitly discharged" }
        let lts := extractBorrowLifetimes s pty
        let paramOrigs := lts.map BorrowOrigin.paramLifetime
        let origs :=
          if lts.isEmpty then []
          else if !inheritedOrigins.isEmpty then inheritedOrigins
          else paramOrigs
        return [{ name := name, kind := k, status := .live, scopeId := scopeId, origins := origs, span := sp }]
      | .boolLit _ _ | .intLit _ _ | .charLit _ _ | .unitLit _ => return []
      | .tuple es _ _ =>
        let mut out : List VarSlot := []
        for e in es do out := (<- go fuel' e) ++ out
        return out
      | .ctor _ _ _ args _ _ =>
        let mut out : List VarSlot := []
        for a in args do out := (<- go fuel' a) ++ out
        return out
      | .record _ _ fs _ _ _ =>
        let mut out : List VarSlot := []
        for (_, _, fp) in fs do out := (<- go fuel' fp) ++ out
        return out
  go 64 pat

/-- Ensure every `linear` slot declared at `scopeId` has been moved/discharged before scope exit. -/
def checkLinearDischarged (file : String) (scopeId : Nat) : OwnEnv -> Except OwnershipError Unit
  | [] => .ok ()
  | slot :: rest =>
    if slot.scopeId == scopeId && slot.kind == .linear then
      match slot.status with
      | .live =>
        .error { file := file, span := slot.span, message := s!"linear value `{slot.name}` must be explicitly discharged before scope exit" }
      | .moved _ => checkLinearDischarged file scopeId rest
    else
      checkLinearDischarged file scopeId rest

/-- Ensure no returned borrow origin references a local variable declared at `scopeId`. -/
def checkNoEscapingScopeBorrow (file : String) (sp : Span) (scopeId : Nat) :
    List BorrowOrigin -> Except OwnershipError Unit
  | [] => .ok ()
  | o :: rest =>
    match o with
    | .localOwner vname sid _ =>
      if sid == scopeId then
        .error { file := file, span := sp, message := s!"cannot return borrow referencing local variable `{vname}` (would dangle after scope exit)" }
      else
        checkNoEscapingScopeBorrow file sp scopeId rest
    | .paramLifetime _ => checkNoEscapingScopeBorrow file sp scopeId rest

def mergeOneSlot (file : String) (sp : Span) (branchEnvs : List OwnEnv) (baseSlot : VarSlot) :
    Except OwnershipError VarSlot :=
  let statuses := branchEnvs.map fun benv =>
    match lookupExactSlot baseSlot benv with
    | some s => s.status
    | none => baseSlot.status
  let anyMoved := statuses.any (fun st => st != .live)
  let allMoved := statuses.all (fun st => st != .live)
  if baseSlot.kind == .linear && anyMoved && !allMoved then
    .error { file := file, span := sp, message := s!"linear value `{baseSlot.name}` is discharged in some branches but left live in others" }
  else
    let finalStatus :=
      if anyMoved then
        match statuses.find? (fun st => st != .live) with
        | some st => st
        | none => .moved sp
      else
        .live
    .ok { baseSlot with status := finalStatus }

def mergeBranchSlots (file : String) (sp : Span) (branchEnvs : List OwnEnv) :
    OwnEnv -> Except OwnershipError OwnEnv
  | [] => .ok []
  | s :: rest =>
    match mergeOneSlot file sp branchEnvs s with
    | .error e => .error e
    | .ok s' =>
      match mergeBranchSlots file sp branchEnvs rest with
      | .error e => .error e
      | .ok rest' => .ok (s' :: rest')

/-- Merge post-branch environments across exhaustive branches (`case` arms / guards).
    Enforces linear branch-agreement (must be discharged in ALL or NONE of the branches). -/
def mergeBranchEnvs (file : String) (sp : Span) (baseEnv : OwnEnv)
    (branchEnvs : List OwnEnv) : Except OwnershipError OwnEnv :=
  match branchEnvs with
  | [] => .ok baseEnv
  | _ :: _ => mergeBranchSlots file sp branchEnvs baseEnv

structure OwnCtx where
  file : String
  tenv : TypeEnv
  subst : Subst
  linVars : List Nat
  nextScope : Nat

def isPlaceExpr : TExpr -> Bool
  | .localVar _ _ _ => true
  | .fieldAccess t _ _ _ _ _ _ _ => isPlaceExpr t
  | .borrow t _ _ => isPlaceExpr t
  | _ => false

/-- Check a place expression in **read-only borrow** mode (used for `&target`, `copy target`,
    `==`/`!=` operands, closure call targets, and reading `Copy` fields). Never moves `target`;
    verifies it is `.live` and returns its `BorrowOrigin`s. -/
def checkExprBorrowed (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv)
    (e : TExpr) : Except OwnershipError (List BorrowOrigin) :=
  match fuel with
  | 0 => .ok []
  | fuel' + 1 =>
    match e with
    | .localVar name _ sp =>
      match lookupSlot name env with
      | none => .ok []
      | some slot =>
        match slot.status with
        | .moved msp =>
          .error { file := ctx.file, span := sp, message := s!"cannot borrow moved value `{name}` (previously moved at {msp.startPos.line}:{msp.startPos.col})" }
        | .live =>
          if !slot.origins.isEmpty then
            .ok slot.origins
          else
            .ok [.localOwner name slot.scopeId slot.span]
    | .fieldAccess target _ _ _ _ _ _ _ =>
      checkExprBorrowed fuel' ctx env target
    | .borrow target _ _ =>
      checkExprBorrowed fuel' ctx env target
    | _ =>
      .ok [.localOwner "_temp" ctx.nextScope (Span.point { offset := 0, line := 1, col := 1 })]

/-- Main ownership & lifetime traversal over a `TExpr`.
    Returns `(updatedEnv, returnedBorrowOrigins)`. -/
private def checkExpr (fuel : Nat) (ctx : OwnCtx) (env : OwnEnv) (liveAfter : List String)
    (inExprBorrows : List BorrowOrigin) (e : TExpr) :
    Except OwnershipError (OwnEnv × List BorrowOrigin) := do
  match fuel with
  | 0 => throw { file := ctx.file, span := Span.point { offset := 0, line := 1, col := 1 }, message := "ownership checker recursion depth exceeded" }
  | fuel' + 1 =>
    match e with
    | .intLit _ _ | .floatLit _ _ | .boolLit _ _ | .charLit _ _ | .stringLit _ _ | .unitLit _
    | .topRef _ _ _ _ | .foreignRef _ _ _ _ | .builtinRef _ _ _ _ | .derivedCompareRef _ _ _ _ =>
      return (env, [])
    | .localVar name _ sp =>
      match lookupSlot name env with
      | none => return (env, [])
      | some slot =>
        match slot.status with
        | .moved msp =>
          throw { file := ctx.file, span := sp, message := s!"use of moved value `{name}` (previously moved at {msp.startPos.line}:{msp.startPos.col}; use `copy {name}` or borrow `&{name}`)" }
        | .live =>
          match slot.kind with
          | .copy => return (env, slot.origins)
          | .affine | .linear =>
            if slot.isCapturedReadOnly then
              throw { file := ctx.file, span := sp, message := s!"cannot move captured variable `{name}` out of closure (borrow `&{name}` or use `copy {name}`)" }
            checkNotBorrowed ctx.file sp slot env liveAfter inExprBorrows
            return (markMoved name sp env, slot.origins)
    | .borrow target _ sp =>
      if isPlaceExpr target then
        let origs <- checkExprBorrowed fuel' ctx env target
        return (env, origs)
      else
        let (env1, _) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, [.localOwner "_temp" ctx.nextScope sp])
    | .copyExpr target srcIsBorrow ty sp =>
      if classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .linear then
        throw { file := ctx.file, span := sp, message := s!"cannot `copy` linear type `{ty.render}`" }
      if srcIsBorrow then
        let (env1, _) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, [])
      else if isPlaceExpr target then
        -- Copying an owned local place borrows it without moving it.
        let _ <- checkExprBorrowed fuel' ctx env target
        return (env, [])
      else
        let (env1, _) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        return (env1, [])
    | .fieldAccess target viaBorrow _ _ _ _ ty _ =>
      let hasBorrow := !(extractBorrowLifetimes ctx.subst ty).isEmpty
      if viaBorrow then
        let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
        let outOrigs := if hasBorrow then origs else []
        return (env1, outOrigs)
      else
        -- Reading a `Copy` field (including `&'a T` fields!) from an owned record place borrows without moving!
        if classifyOwnership ctx.tenv ctx.linVars ctx.subst ty == .copy then
          if isPlaceExpr target then
            let origs <- checkExprBorrowed fuel' ctx env target
            let outOrigs := if hasBorrow then origs else []
            return (env, outOrigs)
          else
            let (env1, origs) <- checkExpr fuel' ctx env liveAfter inExprBorrows target
            let outOrigs := if hasBorrow then origs else []
            return (env1, outOrigs)
        else
          checkExpr fuel' ctx env liveAfter inExprBorrows target
    | .recordUpdate base _ _ updates _ _ =>
      -- Evaluate all update RHS values BEFORE moving `base` (so `{ s | x = s.x + 1 }` works!).
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let baseUsed := collectUsedVars 256 [] base
      let mut remUpdates := updates
      for (_, valExpr) in updates do
        remUpdates := remUpdates.drop 1
        let laterU := remUpdates.foldl (fun a (_, v) => a ++ collectUsedVars 256 [] v) (baseUsed ++ liveAfter)
        let (envNext, origs) <- checkExpr fuel' ctx curEnv laterU curBorrows valExpr
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      let (envEnd, baseOrigs) <- checkExpr fuel' ctx curEnv liveAfter curBorrows base
      return (envEnd, unionOrigins baseOrigs allOrigs)
    | .ctorVal _ _ _ args _ _ | .tupleLit args _ _ | .arrayLit args _ _ _ =>
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let mut rem := args
      for a in args do
        rem := rem.drop 1
        let later := rem.foldl (fun acc x => acc ++ collectUsedVars 256 [] x) liveAfter
        let (envNext, origs) <- checkExpr fuel' ctx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      return (curEnv, allOrigs)
    | .recordLit _ _ fields _ _ =>
      let exprs := fields.map Prod.snd
      let mut curEnv := env
      let mut curBorrows := inExprBorrows
      let mut allOrigs : List BorrowOrigin := []
      let mut rem := exprs
      for a in exprs do
        rem := rem.drop 1
        let later := rem.foldl (fun acc x => acc ++ collectUsedVars 256 [] x) liveAfter
        let (envNext, origs) <- checkExpr fuel' ctx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        allOrigs := unionOrigins allOrigs origs
      return (curEnv, allOrigs)
    | .unary _ arg _ _ =>
      checkExpr fuel' ctx env liveAfter inExprBorrows arg
    | .binary .and lhs rhs _ _ sp | .binary .or lhs rhs _ _ sp =>
      -- Short-circuiting: RHS only runs conditionally, so treat RHS as conditional branch!
      let rhsUsed := collectUsedVars 256 [] rhs
      let (env1, _) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let (env2, _) <- checkExpr fuel' ctx env1 liveAfter inExprBorrows rhs
      let merged <- mergeBranchEnvs ctx.file sp env1 [env1, env2]
      return (merged, [])
    | .binary .eq lhs rhs _ _ _ | .binary .neq lhs rhs _ _ _ =>
      -- Built-in `==` / `!=` borrows place operands read-only without moving them!
      let rhsUsed := collectUsedVars 256 [] rhs
      let (env1, o1) <-
        if isPlaceExpr lhs then
          let os <- checkExprBorrowed fuel' ctx env lhs
          pure (env, os)
        else
          checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let borrows2 := unionOrigins inExprBorrows o1
      let (env2, _) <-
        if isPlaceExpr rhs then
          let _ <- checkExprBorrowed fuel' ctx env1 rhs
          pure (env1, [])
        else
          checkExpr fuel' ctx env1 liveAfter borrows2 rhs
      return (env2, [])
    | .binary _ lhs rhs _ _ _ =>
      let rhsUsed := collectUsedVars 256 [] rhs
      let (env1, o1) <- checkExpr fuel' ctx env (rhsUsed ++ liveAfter) inExprBorrows lhs
      let (env2, _) <- checkExpr fuel' ctx env1 liveAfter (unionOrigins inExprBorrows o1) rhs
      return (env2, [])
    | .call callee args retTy _ =>
      let argsUsed := args.foldl (fun acc x => acc ++ collectUsedVars 256 [] x) liveAfter
      -- Calling a closure place (`f x`) borrows `f` without moving it!
      let (env0, calOrigs) <-
        if isPlaceExpr callee then
          let os <- checkExprBorrowed fuel' ctx env callee
          pure (env, os)
        else
          checkExpr fuel' ctx env argsUsed inExprBorrows callee
      let mut curEnv := env0
      let mut curBorrows := unionOrigins inExprBorrows calOrigs
      let mut perArgOrigs : List (List BorrowOrigin) := []
      let mut allArgOrigs : List BorrowOrigin := []
      let mut rem := args
      for a in args do
        rem := rem.drop 1
        let later := rem.foldl (fun acc x => acc ++ collectUsedVars 256 [] x) liveAfter
        let (envNext, origs) <- checkExpr fuel' ctx curEnv later curBorrows a
        curEnv := envNext
        curBorrows := unionOrigins curBorrows origs
        perArgOrigs := perArgOrigs ++ [origs]
        allArgOrigs := unionOrigins allArgOrigs origs
      -- Propagate only the argument borrow origins matching the return type's lifetime(s)!
      let retLts := extractBorrowLifetimes ctx.subst retTy
      let retOrigs :=
        if retLts.isEmpty then []
        else
          let calleeTy :=
            match applySubst ctx.subst (texprTy callee) with
            | .borrow _ inner => inner
            | other => other
          match calleeTy with
          | .fn paramTys calleeRetTy =>
            let sigRetLts := extractBorrowLifetimes ctx.subst calleeRetTy
            let matched := (paramTys.zip perArgOrigs).foldl (fun acc (pty, aOrigs) =>
              let pLts := extractBorrowLifetimes ctx.subst pty
              if pLts.any (fun lt => sigRetLts.contains lt) then unionOrigins acc aOrigs
              else acc) []
            if matched.isEmpty && !allArgOrigs.isEmpty then allArgOrigs else matched
          | _ => allArgOrigs
      return (curEnv, retOrigs)
    | .lambda params body _ sp =>
      -- 1. Check all captured outer variables: FORBID capturing `linear` values (SPEC.md Section 3)!
      let paramNames := params.foldl (fun acc (p, _) => acc ++ collectPatNames 64 p) []
      let freeOuter := collectUsedVars 512 paramNames body
      let mut curEnv := env
      let mut capOrigins : List BorrowOrigin := []
      let mut capturedEnv : OwnEnv := []
      let mut seenCap : List String := []
      for vname in freeOuter do
        if !seenCap.contains vname then
          seenCap := vname :: seenCap
          if let some slot := lookupSlot vname curEnv then
            match slot.status with
            | .moved msp =>
              throw { file := ctx.file, span := sp, message := s!"closure captures already-moved value `{vname}` (moved at {msp.startPos.line}:{msp.startPos.col})" }
            | .live =>
              match slot.kind with
              | .linear =>
                throw { file := ctx.file, span := sp, message := s!"closures may not capture linear value `{vname}` (pass it as a lambda parameter instead)" }
              | .affine =>
                if slot.isCapturedReadOnly then
                  throw { file := ctx.file, span := sp, message := s!"nested closure cannot move outer captured variable `{vname}` (use `copy {vname}` or `&{vname}`)" }
                checkNotBorrowed ctx.file sp slot curEnv liveAfter inExprBorrows
                curEnv := markMoved vname sp curEnv
                capOrigins := unionOrigins capOrigins slot.origins
                capturedEnv := capturedEnv ++ [{ slot with status := .live, isCapturedReadOnly := true }]
              | .copy =>
                capOrigins := unionOrigins capOrigins slot.origins
                capturedEnv := capturedEnv ++ [slot]
      -- 2. Check lambda body with lambda params (which MAY be `linear`!) + captured non-linear vars.
      let lamScope := ctx.nextScope + 1
      let lamCtx := { ctx with nextScope := lamScope }
      let mut lamParamSlots : List VarSlot := []
      for (pp, _) in params do
        let ps <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst lamScope [] pp
        lamParamSlots := ps ++ lamParamSlots
      let (lamEndEnv, lamOrigs) <- checkExpr fuel' lamCtx (lamParamSlots ++ capturedEnv) [] [] body
      checkLinearDischarged ctx.file lamScope lamEndEnv
      checkNoEscapingScopeBorrow ctx.file sp lamScope lamOrigs
      return (curEnv, capOrigins)
    | .letIn binds body _ sp =>
      let letScope := ctx.nextScope + 1
      let innerCtx := { ctx with nextScope := letScope }
      let mut curEnv := env
      let bodyUsed := collectUsedVars 256 [] body
      let mut remBinds := binds
      for b in binds do
        remBinds := remBinds.drop 1
        let later :=
          remBinds.foldl (fun acc nb => acc ++ collectUsedVars 256 [] nb.rhs) (bodyUsed ++ liveAfter)
        let (envAfterRhs, rhsOrigs) <- checkExpr fuel' innerCtx curEnv later inExprBorrows b.rhs
        let newSlots <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst letScope rhsOrigs b.pat
        curEnv := newSlots ++ envAfterRhs
      let (envEnd, bodyOrigs) <- checkExpr fuel' innerCtx curEnv liveAfter inExprBorrows body
      checkLinearDischarged ctx.file letScope envEnd
      checkNoEscapingScopeBorrow ctx.file sp letScope bodyOrigs
      let outerEnv := envEnd.filter (fun s => s.scopeId != letScope)
      return (outerEnv, bodyOrigs)
    | .caseGuards guards _ sp =>
      let mut curEnv := env
      let mut branchEnvs : List OwnEnv := []
      let mut allOrigs : List BorrowOrigin := []
      let mut remGs := guards
      for g in guards do
        remGs := remGs.drop 1
        let laterGuards := remGs.foldl (fun acc ng =>
          let cu := match ng.cond with | some c => collectUsedVars 256 [] c | none => []
          acc ++ cu ++ collectUsedVars 256 [] ng.body) liveAfter
        let bodyUsed := collectUsedVars 256 [] g.body
        match g.cond with
        | some condExpr =>
          let (envAfterCond, _) <- checkExpr fuel' ctx curEnv (bodyUsed ++ laterGuards) inExprBorrows condExpr
          curEnv := envAfterCond
        | none => pure ()
        let (envArm, armOrigs) <- checkExpr fuel' ctx curEnv liveAfter inExprBorrows g.body
        branchEnvs := branchEnvs ++ [envArm]
        allOrigs := unionOrigins allOrigs armOrigs
      let merged <- mergeBranchEnvs ctx.file sp env branchEnvs
      return (merged, allOrigs)
    | .caseOf scrut _ _ arms _ sp =>
      let armsUsed := arms.foldl (fun acc a =>
        let pNames := collectPatNames 64 a.pat
        let au :=
          match a.body with
          | some b => collectUsedVars 256 pNames b
          | none => a.guards.foldl (fun ga g =>
              let cu := match g.cond with | some c => collectUsedVars 256 pNames c | none => []
              ga ++ cu ++ collectUsedVars 256 pNames g.body) []
        acc ++ au) liveAfter
      let (envAfterScrut, scrutOrigs) <-
        checkExpr fuel' ctx env (armsUsed ++ liveAfter) inExprBorrows scrut
      let mut branchEnvs : List OwnEnv := []
      let mut allOrigs : List BorrowOrigin := []
      let armScope := ctx.nextScope + 1
      let armCtx := { ctx with nextScope := armScope }
      for arm in arms do
        let patSlots <- bindTPatSlots ctx.file ctx.tenv ctx.linVars ctx.subst armScope scrutOrigs arm.pat
        let armStartEnv := patSlots ++ envAfterScrut
        let (armEndEnv, armOrigs) <-
          match arm.body with
          | some b => checkExpr fuel' armCtx armStartEnv liveAfter inExprBorrows b
          | none =>
            checkExpr fuel' armCtx armStartEnv liveAfter inExprBorrows (.caseGuards arm.guards .unit sp)
        checkLinearDischarged ctx.file armScope armEndEnv
        checkNoEscapingScopeBorrow ctx.file sp armScope armOrigs
        branchEnvs := branchEnvs ++ [armEndEnv.filter (fun s => s.scopeId != armScope)]
        allOrigs := unionOrigins allOrigs armOrigs
      let merged <- mergeBranchEnvs ctx.file sp envAfterScrut branchEnvs
      return (merged, allOrigs)

/-- Verify affine ownership, read-only lifetimes, and linear discharge for every function in a `TModule`. -/
def checkModuleOwnership (tm : TModule) : Except OwnershipError Unit := do
  let tenv : TypeEnv := { adts := tm.adts, records := tm.records }
  for f in tm.functions do
    let fnScope : Nat := 1
    let ctx : OwnCtx :=
      { file := tm.file, tenv := tenv, subst := tm.subst, linVars := f.linearVars, nextScope := fnScope }
    let mut paramSlots : List VarSlot := []
    for (pp, _) in f.params do
      let ps <- bindTPatSlots tm.file tenv f.linearVars tm.subst fnScope [] pp
      paramSlots := ps ++ paramSlots
    if let some decExpr := f.decreases then
      -- Ghost termination measure: verify borrow/move hygiene on an isolated snapshot of params.
      let _ <- checkExpr 2048 ctx paramSlots [] [] decExpr
    let (endEnv, retOrigs) <- checkExpr 2048 ctx paramSlots [] [] f.body
    -- 1. Every `linear` parameter must be discharged on all paths.
    checkLinearDischarged tm.file fnScope endEnv
    -- 2. No borrow to any local variable or owned by-value parameter may escape on return!
    for o in retOrigs do
      match o with
      | .localOwner vname _ _ =>
        throw { file := tm.file, span := f.span, message := s!"cannot return borrow referencing local value `{vname}` from `{f.displayName}` (would dangle after return)" }
      | .paramLifetime lt =>
        let expectedRetLts := extractBorrowLifetimes tm.subst f.retTy
        if !expectedRetLts.isEmpty && !expectedRetLts.contains lt then
          throw { file := tm.file, span := f.span, message := s!"returned borrow lifetime `'{lt}` does not match declared return lifetime in `{f.displayName}`" }

end Xylem.Core
